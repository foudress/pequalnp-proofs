import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import Mathlib
import PEqualNP.Defs

/- Gate elimination, input relabeling and table search adapted from odinfree, open-goat/pequalnp-proofs PR 73804. Apache License 2.0. -/

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.V_meta_111639__k12_aux

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end PEqualNP.Outside.V_meta_111639__k12_aux

namespace PEqualNP.Outside.V_meta_111639__k12_aux

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end PEqualNP.Outside.V_meta_111639__k12_aux

namespace PEqualNP.Outside.V_meta_111639__k12_aux

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_111639__k12_aux

namespace PEqualNP.Outside.V_meta_111639__k12_aux.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.Outside.V_meta_111639__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_111639__k12_aux.TableSearch

open PEqualNP.CircuitLowerBounds

def gt (M : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0

def tstep (M : ℕ) (T : List ℕ) (g : Gate) : List ℕ :=
  T ++ [gt M g.op (g.inputs.map fun i => T.getD i 0)]

def tabs (M : ℕ) (T0 : List ℕ) (gs : List Gate) : List ℕ :=
  gs.foldl (tstep M) T0

def GOk (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem gt_testBit (M p : ℕ) (hM : M.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ)
    (hl : l.length ≤ 2) :
    (gt M op l).testBit p = op.eval (l.map fun t => t.testBit p) := by
  match l, hl with
  | [], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, hM]
  | [a], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, Nat.testBit_xor, hM]
  | [a, b], _ =>
    rcases hop with h | h | h <;> subst h <;>
      simp [gt, GateOp.eval, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor, hM]

theorem getD_map_testBit (T : List ℕ) (p i : ℕ) :
    (T.map fun t => t.testBit p).getD i false = (T.getD i 0).testBit p := by
  rw [show false = (0 : ℕ).testBit p by simp, List.getD_map]

theorem wires_tabs (M p : ℕ) (hM : M.testBit p = true) :
    ∀ (gs : List Gate) (T0 : List ℕ), (∀ g ∈ gs, GOk g) →
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (T0.map fun t => t.testBit p)
        = (tabs M T0 gs).map fun t => t.testBit p := by
  intro gs
  induction gs with
  | nil => intro T0 _; rfl
  | cons g gs ih =>
    intro T0 hok
    have hg := hok g (by simp)
    have e : (T0.map fun t => t.testBit p) ++
        [g.op.eval (g.inputs.map fun i => (T0.map fun t => t.testBit p).getD i false)]
        = (tstep M T0 g).map fun t => t.testBit p := by
      simp only [tstep, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [gt_testBit M p hM g.op hg.1 _ (by simpa using hg.2), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact getD_map_testBit T0 p i
    simp only [List.foldl_cons]
    rw [e]
    exact ih _ (fun g' hg' => hok g' (by simp [hg']))

def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))

def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l

theorem mem_nub (x : ℕ) : ∀ l : List ℕ, x ∈ nub l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [nub]
  | cons a l ih =>
    simp only [nub]
    split
    · rename_i h
      simp only [List.contains_iff_mem] at h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h') <;> [exact (ih.1 h); exact h']
    · simp [ih]

def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))

def reach (M : ℕ) (good : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, S => (0 :: S).any good
  | k + 1, S => (0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])

theorem cands_mono (M : ℕ) (S S' : List ℕ) (h : ∀ x, x ∈ S → x ∈ S') (t : ℕ)
    (ht : t ∈ cands M S) : t ∈ cands M S' := by
  have h0 : ∀ x, x ∈ (0 :: S) → x ∈ (0 :: S') := by
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · simp [hx]
    · exact List.mem_cons_of_mem _ (h x hx)
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  rcases ht with ht | ht | ((⟨a, ha, e⟩ | ht) | ⟨a, ha, b, hb, e⟩) | ⟨a, ha, b, hb, e⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨a, ?_, e⟩))))
    have := h0 a (by simpa using ha); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ?_))))
    have := h0 t (by simpa using ht); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inr ⟨a, ?_, b, ?_, e⟩)))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this
  · refine Or.inr (Or.inr (Or.inr ⟨a, ?_, b, ?_, e⟩))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this

theorem mem_next (M : ℕ) (S : List ℕ) (t : ℕ) : t ∈ next M S ↔ t ∈ cands M S ∧ t ∉ S := by
  simp [next, mem_nub]

theorem any_congr_mem (l l' : List ℕ) (f f' : ℕ → Bool) (hl : ∀ x, x ∈ l ↔ x ∈ l')
    (hf : ∀ x, f x = f' x) : l.any f = l'.any f' := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).1 hx, by rw [← hf]; exact e⟩
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).2 hx, by rw [hf]; exact e⟩

theorem reach_congr (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S S' : List ℕ),
    (∀ x, x ∈ S ↔ x ∈ S') → reach M good k S = reach M good k S' := by
  intro k
  induction k with
  | zero =>
    intro S S' h
    simp only [reach]
    exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
  | succ k ih =>
    intro S S' h
    simp only [reach]
    congr 1
    · exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
    · apply any_congr_mem
      · intro x
        rw [mem_next, mem_next]
        exact ⟨fun ⟨a, b⟩ => ⟨cands_mono M S S' (fun y => (h y).1) x a, by rwa [← h]⟩,
          fun ⟨a, b⟩ => ⟨cands_mono M S' S (fun y => (h y).2) x a, by rwa [h]⟩⟩
      · intro t
        exact ih _ _ (by intro x; simp [h])

theorem reach_of_zero (M : ℕ) (good : ℕ → Bool) (S : List ℕ) (h : reach M good 0 S = true) :
    ∀ k, reach M good k S = true := by
  intro k
  cases k with
  | zero => exact h
  | succ k => simp only [reach] at h ⊢; simp [h]

theorem reach_succ (M : ℕ) (good : ℕ → Bool) (k : ℕ) (S : List ℕ) :
    reach M good (k + 1) S
      = ((0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])) := rfl

theorem reach_mono (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S : List ℕ),
    reach M good k S = true → reach M good (k + 1) S = true := by
  intro k
  induction k with
  | zero => intro S h; exact reach_of_zero M good S h 1
  | succ k ih =>
    intro S h
    rw [reach_succ M good k S] at h
    rw [reach_succ M good (k + 1) S]
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, ih _ e⟩

theorem getD_mem_zero (S : List ℕ) (o : ℕ) : S.getD o 0 ∈ (0 :: S) := by
  rw [List.getD_eq_getElem?_getD]
  cases hs : S[o]? with
  | none => simp
  | some v => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hs)

theorem mem_cands_not (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) :
    M ^^^ a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))))

theorem mem_cands_copy (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) : a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ha))))

theorem mem_cands_and (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a &&& b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩))))

theorem mem_cands_or (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a ||| b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩)))

theorem gt_mem (M : ℕ) (S : List ℕ) (g : Gate) (hg : GOk g) :
    gt M g.op (g.inputs.map fun i => S.getD i 0) ∈ cands M S := by
  obtain ⟨hop, hl⟩ := hg
  have hm : ∀ i, S.getD i 0 ∈ (0 :: S) := getD_mem_zero S
  generalize g.inputs = ins at hl ⊢
  match ins, hl with
  | [], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp [gt, cands]
  | [i], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_not M S _ (hm i)
  | [i, j], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_and M S _ _ (hm i) (hm j)
    · exact mem_cands_or M S _ _ (hm i) (hm j)
    · exact mem_cands_not M S _ (hm i)

theorem reach_sound (M : ℕ) (good : ℕ → Bool) : ∀ (gs : List Gate) (k : ℕ) (S : List ℕ)
    (o : ℕ), gs.length ≤ k → (∀ g ∈ gs, GOk g) → good ((tabs M S gs).getD o 0) = true →
    reach M good k S = true := by
  intro gs
  induction gs with
  | nil =>
    intro k S o _ _ hgood
    apply reach_of_zero
    simp only [reach, List.any_eq_true]
    exact ⟨_, getD_mem_zero S o, hgood⟩
  | cons g gs ih =>
    intro k S o hk hok hgood
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hg := hok g (by simp)
    set t := gt M g.op (g.inputs.map fun i => S.getD i 0) with ht
    have h1 : reach M good k' (S ++ [t]) = true :=
      ih k' (S ++ [t]) o (by simpa using hk) (fun g' hg' => hok g' (by simp [hg'])) hgood
    by_cases hin : t ∈ S
    · have e : reach M good k' (S ++ [t]) = reach M good k' S :=
        reach_congr M good k' _ _ (by intro x; simp only [List.mem_append, List.mem_singleton]
                                      constructor
                                      · rintro (h | rfl) <;> assumption
                                      · exact Or.inl)
      exact reach_mono M good k' S (e ▸ h1)
    · simp only [reach, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨t, (mem_next M S t).2 ⟨gt_mem M S g hg, hin⟩, h1⟩

theorem mod_eq_of_testBit (B t tgt : ℕ) (htgt : tgt < 2 ^ B)
    (h : ∀ p, p < B → t.testBit p = tgt.testBit p) : t % 2 ^ B = tgt := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < B
  · simp [hi, h i hi]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le htgt (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lower_of_search (n B : ℕ) (f : (Fin n → Bool) → Bool) (T0 : List ℕ) (tgt k : ℕ)
    (htgt : tgt < 2 ^ B)
    (hpt : ∀ p, p < B → ∃ x : Fin n → Bool, List.ofFn x = T0.map (fun t => t.testBit p) ∧
      f x = tgt.testBit p)
    (hsearch : reach (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) k T0 = false) :
    ¬ HasCircuitSize n f k := by
  rintro ⟨C, hC, hsize, hev⟩
  have hok : ∀ g ∈ C.gates, GOk g := by
    intro g hg
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simpa [Set.mem_insert_iff] using h1
  have hgood : (fun t => t % 2 ^ B == tgt) ((tabs (2 ^ B - 1) T0 C.gates).getD C.output 0)
      = true := by
    simp only [beq_iff_eq]
    apply mod_eq_of_testBit B _ tgt htgt
    intro p hp
    obtain ⟨x, hx, hfx⟩ := hpt p hp
    have hM : (2 ^ B - 1).testBit p = true := by
      rw [Nat.testBit_two_pow_sub_one]; simpa using hp
    have := hev x
    rw [hfx] at this
    rw [← this, Circuit.eval, Circuit.wires, hx, wires_tabs _ p hM _ _ hok,
      getD_map_testBit]
  have := reach_sound (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) C.gates k T0 C.output hsize hok hgood
  rw [hsearch] at this
  exact absurd this (by decide)

end PEqualNP.Outside.V_meta_111639__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_111639__k12_aux.BaseMask_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xfff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xfff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xfffafffaf000f000fffafffaf000f000fffafffaf000f000fffafffaf000f000
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffffeeee88880000ffffeeee88880000ffffeeee88880000ffffeeee88880000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfffcfffcf000f000fffcfffcf000f000fffcfffcf000f000fffcfffcf000f000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffffafaf0f00000fffffafaf0f00000fffffafaf0f00000fffffafaf0f00000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfffffcfcf0f00000fffffcfcf0f00000fffffcfcf0f00000fffffcfcf0f00000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffffffaaff000000ffffffaaff000000ffffffaaff000000ffffffaaff000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffffffccff000000ffffffccff000000ffffffccff000000ffffffccff000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfff8f000fff8f000fff8f000fff8f000fff8f000fff8f000fff8f000fff8f000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfffefffef000f000fffefffef000f000fffefffef000f000fffefffef000f000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfffffefef8f80000fffffefef8f80000fffffefef8f80000fffffefef8f80000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffffffafff0f000fffffffafff0f000fffffffafff0f000fffffffafff0f000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffffeeff880000ffffffeeff880000ffffffeeff880000ffffffeeff880000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffffcfff0f000fffffffcfff0f000fffffffcfff0f000fffffffcfff0f000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffffefff8f000fffffffefff8f000fffffffefff8f000fffffffefff8f000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_28
def pairsG : List (Nat × Nat) := [(4, 12), (4, 20), (8, 12), (8, 24), (16, 20), (16, 24)]
def r1sG : List Nat := [4, 4, 8, 8, 16, 16]
def r2sG : List Nat := [12, 20, 12, 24, 20, 24]
def mpG : Nat := 0x3f
def pool6G : List Nat := [8813542904844]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000220022010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab57
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_28 == dom_28) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 4 := S_28.noCircuit

def isoMv_44 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_44 : Lower dom_44 roots_44 goal_44 4 :=
  lower_iso isoMv_44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

def isoMv_52 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

def isoMv_56 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x222200002222, 32, 33)] (by decide +kernel) (by decide +kernel) low_44

namespace S_51
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 19), (3, 35), (16, 48), (17, 19), (17, 49), (18, 19), (18, 50), (32, 33), (32, 34), (32, 48)]
def r1sG : List Nat := [1, 2, 3, 3, 16, 17, 17, 18, 18, 32, 32, 32]
def r2sG : List Nat := [33, 34, 19, 35, 48, 19, 49, 19, 50, 33, 34, 48]
def mpG : Nat := 0xfff
def pool6G : List Nat := [35197560234529]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000f0000000f0000c000c000c000ca000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe001f018e06d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf5b9f45ae2ed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(4, 12), (4, 20), (4, 36), (8, 12), (8, 24), (8, 40), (16, 20), (16, 24), (16, 48), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [4, 4, 4, 8, 8, 8, 16, 16, 16, 32, 32, 32]
def r2sG : List Nat := [12, 20, 36, 12, 24, 40, 20, 24, 48, 36, 40, 48]
def mpG : Nat := 0xfff
def pool6G : List Nat := [17609905939476, 17626614205464, 35218801298472, 8813542904844, 35253161038896, 35201688800292, 8813812392984, 8813544478732]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x503c3d584cbf1402
  | 4, 0 => 0x735e1a1a570f8d582e5b6ebd28ec9def0c0948e3
  | 5, 0 => 0x729331ec4a69f4f61b2067e019c518d4
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800880088044444444440044022222222202020211110000111100008888888800000004444440044444402222202022222021110111011101110
  | 0, 1 => 0x88008800880088000444400004446222222222220001010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6540432104
  | 4, 0, 0 => 0x321785954785038ba4932785534075
  | 5, 0, 0 => 0x347845347853147850348b4
  | 6, 0, 0 => 0x34784
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38e38e071c0e001f81c703f
  | 0, 1 => 0xfc7e3ffc0007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4b9fbdf6f9d2f24dfbbdf6ff
  | 0, 1 => 0xb4662dff624f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x729331ec19c518d4007a74cf
  | 5, 0 => 0x1edfd11c037515a8020372d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5
  | 5, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S_60.noCircuit

def isoMv_46 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

def isoMv_53 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

def isoMv_54 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

def isoMv_57 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

def isoMv_58 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 18, 19), (0xcccccccc, 17, 19)] (by decide +kernel) (by decide +kernel) low_28

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 32, 33)] (by decide +kernel) (by decide +kernel) low_46

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 19), (3, 35), (4, 20), (4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (16, 20), (16, 48), (17, 19), (17, 21), (17, 49), (18, 19), (18, 22), (18, 50), (32, 33), (32, 34), (32, 36), (32, 48)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 16, 16, 17, 17, 17, 18, 18, 18, 32, 32, 32, 32]
def r2sG : List Nat := [33, 34, 19, 35, 20, 36, 21, 37, 22, 38, 23, 39, 20, 48, 19, 21, 49, 19, 22, 50, 33, 34, 36, 48]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [35261967966498, 35257506141232, 19821814096147, 18722302468627, 35214740103713, 35214741083172, 19864762851603, 35214723326242, 35257689776673]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 4
  | 5 => 18
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc12a77e5bb0d8407b6a879ef1bd78d48
  | 5, 0 => 0xa542467ea52812d9a0dd3c66822e4cb17e36a1b879ebcb4579d197a076e444895f214d1339386904378b88fd2e297cdd27b801ee2352f7d61fd54fb919b85bdb155351c30392d44e
  | 6, 0 => 0xd8f9f269bef1a836ba2e0454a5e2e6eb97e340d8963660d167d0cec255bbd1f427b801ee236d2b7b2352f7d61249c6e811927a610322b61c003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000fc00fc00fc00fcfa00fa00fa00fa0000ff000000ffff00ff00ff0000ff00f000f000f0cc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0x55005500550055ff000000000000ff00aa00aa00aaf000f000f000f03300330033003305000500050005ff000000ff000000000000ff00ff
  | 0, 2 => 0xff00ff00cc00ccff00f000ff00f0ff00aa00ff00aaff00ff00f000f00f000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3a4ca4498a84398a44188204
  | 5, 0, 0 => 0x3841022c4e928552c0bd0a7485f053b02f229c4908146e6040a03a4c543a4c5029da960552c0810a76040453a58152a4ac0a14e56048a74958b5
  | 5, 0, 1 => 0x1210410ac080885
  | 6, 0, 0 => 0x2874b02063cd2c0818e973020601d2c0814074958153a4ac0818674b02063a58102180960408501d210414076040453a5810118074b00b589d2c0818f24b0206
  | 7, 0, 0 => 0x74b0205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000000e0ffe01cffdf00ffffff000000ff00e0f0e01cccd
  | 0, 1 => 0xfe333200000001cccd000ff0f1f0f1fe30020ff0000fffff
  | 0, 2 => 0xfe0f0e0ffff00ffccdf00ff0fff00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf92aab6edffe57dffd700aabffffffcdbff02e4f0e13cccd
  | 0, 1 => 0xec33328920009beccd449ff0d1b0f1a820028ff55406d554
  | 0, 2 => 0xff6fafcffff49ffdddfdbffbbb600f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 18
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbfb70f65ac2d2c5ca5e2e6eb9ceb4dcc97e340d8879f7719765aec5e6cf22bba68111a2b567cb6dc3e50664131d366d8236d2b7b156d856811927a6108a2a958046f0bf6005678fc
  | 6, 0 => 0xa3f876e69661eed382092a6e6e2182753ed527902932dee32659db280ed4e76f0893e084
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x802e1056
  | 6, 0 => 0x30a58
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 3 => checkCutEntry dom_52 roots_52 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 32, 33)] (by decide +kernel) (by decide +kernel) low_60

def isoMv_59 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

def isoMv_62 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 19), (3, 35), (4, 12), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 20), (16, 24), (16, 48), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (18, 22), (18, 26), (18, 50), (32, 33), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 32, 32, 32, 32, 32]
def r2sG : List Nat := [33, 34, 19, 35, 12, 20, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 12, 24, 40, 13, 25, 41, 14, 26, 42, 15, 27, 43, 20, 24, 48, 19, 21, 25, 49, 19, 22, 26, 50, 33, 34, 36, 40, 48]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [19864762851603, 18721948568596, 11021189649420, 35261967970338, 35257689780257, 18739061001240, 35214623575076, 19821814096147, 18722302468627, 9917366277132, 35257573251120, 35231736335400, 19838572694552, 35214723326242, 19821460196372, 19838993967128, 18721948240916, 18722302469140, 35214740103713, 35214723323938, 35214724240420, 35214741083172, 19838993965331, 35231919969313, 12124980058124, 35257689776673, 35261967966498, 35257506141232, 12124980057100, 12124996114444, 12125232178200, 7726933549324, 18739061066776, 35214723330082, 18721947850772, 18721947916308, 35214740101153, 12124996899852, 35257505287216, 12124996900876, 35261867625520, 35257572658224]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 174
  | 6 => 591
  | 7 => 735
  | 8 => 195
  | 9 => 16
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5f8456d3594383f204296f16
  | 5, 0 => 0x1c0adce91bc771ce1ba133741b797ef01af380041ae6e4081a7101591a4c0d871a41afa319fd59a118ae5381180e5c5717bc70a7178275db15b43c8d15a78799137444ce12765b03124606d0123db55a11cfbfa3118c50b510adb7fc1067c0f01036477d100b833c0f2e17b30ed8d2ce0e95613a0e3205160ccda1b20c59ba670be3b0c80b5c6d360ae962690aaa165d0a47018b09b7aa3b09855e6208a3e7b107ba667407b305fb06a02253063830bd05fd93d805c7b0e0044718d1043e19a903f4039803f1f4cc02d27d3802a255d6028bfd340200611201b2701901af507601ac1461015a60df013a6be800a05f1c0095f34d007be0a5005da4aa001022cb
  | 5, 1 => 0x531938da524fb51050c161d64fd573504e5ff24c4e42fa504d8644374d2d98264cce09f64bba618b4a009a6b486c9c7e47e1f81e46ae1da646a092c2467bd758463d88f64600e2184391389a434d182b412b81043f6cd3f33f456d173f39f5f13ceb2f8c3bc76ed83b57319f3b3502b6399e0756388d7b0c37b3493e363d7a6935f11e4f32e4c1bb329504c33281b2333271741e31b81d832d4666612cdda03a2cd05ab32cc0aa752ae7571f2a83229b28eabb902546a67f2452fac223da0b6b23b01fe823a2abd02397f5bc22ea25ae220177d820fe81791fa612f21e78c84a1e6427291e61797c1d416c5d1d1ba8fc1c8b40a61c6dc5ba1c4382921c39d4fe
  | 5, 2 => 0xb9d423d8a89ea8cfa653c067a3d937af9f7c97e49d88f90997f13df38f4176b68ed1dfcd8e493d0e8df81b2b8c2a9bd18949e0e98605ad208371888b81e969c97beee9617b6c8fee7a06537378a8e61175442d3870b2cdda6fbc6f4a6e6ad55a6cd0bfbe6cc99a7f69ceffc365069d346488359964032628639ec49860f9d9db5fc17df75f8b3a8d5e9ad3fc5e81508e5d9c62db5b06b534571879bc55c96a73558b860e555802b4554afa6255239c995462d1f8537f3087
  | 6, 0 => 0x950fac809311e9f091f1354091583ce0908e47608fb01d608d7f62e08d0a46b08b4332f08adac940879ebfa087951e20867eb71081e653207f97c9a07f1c28d07e8a2d707e5438307b019960772d96307033fe306eb408906df330406c27fff06beaf0c06a8ba06064e55dd06071a810606885405c5297105b823ad05aa30f205a2eb880569adad05250efe04ff120e04dc1f3604cc61c104bce469046eaa6e03ce8c6403a2fd39036f64420349bb5e0343d3130325994e02ca838102850eea027562600248b02902129b7101fc174e01f8929e01e272b901b79ac201640cde01544bef012800bb00d0e4e5007b3fe10070bcb4006420b8005262f1000980d9
  | 6, 1 => 0x123de601123c9b3f121863ee11daed1611be5f0d11a98a9f118e7a63114f6c78114749ec1137f94f1134a33310e7e0b910e0d4b91056a42a100dd2850ff926d90f92dd450f88a4a50f880a8d0f62cd430f0791020f06c4770f020edc0f00f3070efd143c0ec8d6290ebe8f150e97292d0e80af7f0e79d4980e54c2180e4b9e190e4809d60e346b810e2146200e1ee6000e11f88e0dff33860df5f3860de803ae0ddae3560d7166e60d397a6a0cf727850c7961ef0c68b8820c5cd6b00c277c5c0bd4b1ba0bad6aff0b92d3d90b5237ee0ae7405c0adb5b230ace08150abec1080aa1e3fc0a70b5070a40b3cd0a3e90ca0a29221309e0a4cb09b7aa3b09b49a34
  | 6, 2 => 0x1d103e831cbd6dcc1cb0931f1ca6c5da1c22868e1c19efbe1bef42cf1bd805f21b9a012c1b797ef01b3a2e0e1afa21601aceac051aab474c1a535d031a2c019b1a2a877719ee6cb719e1bf8719c3b3bc1954ec881945ad39193f10f91931a3ed192a78991916829d190b66b918f5aae118313ba01808eb2117d34b2c17c8957217bac80d1760e0611727b1de16c213a916a15c2216287bc01625a4bd16157d2215fdcef015eae9571598c2941596f34f152f2c99151cb9b41505021b14e2cb63149a03531493f6ed146cb72714648b73144b02051447a38e13d474ed13c728d41374c98913668491133477c013342de2131ff92212b7be21129c3c5c125adcea
  | 6, 3 => 0x27ce3234278d09482760e50927518e3527307530272e5e0826bc1e9326b8e205269ad886269432d5267b850c26705db0261ecce925e1dcf925d8f96e259323702591c76d2579072b256e4ed12546a67f24e3bb3024bccb4d24b0d88924a2e52b2493dffa2451cd3124490a3b2366bbb12364e6f42335adb72301955722c97c8a2262d15a22508823222f4cf522232f242215cc6c22139a642209032c2203c45b21897f6a210e6dbf20ec394020c393d720accd4d1fe14d0c1f826fa01f73fbde1f6445561f1b44061eb7607a1e8ecbb41e73b0a61e5a133d1e4c05241e3308ee1e0d39b91ded66c51de5ef501dde58651d8ab8771d85f26f1d7ece041d325fc5
  | 6, 4 => 0x338def0e333ee900331bb29632fc7e7c32fa775732eec14b32dec133324eb93031feac2f31f273f131dead633184a882317ecfd0313b8def3120427a30dc62bf30ae2a2e3095348c3064c4432ff76dec2ff128e72fdfdef42f793f8f2f3cb4dd2f2f98662f19cddd2ee1413f2edcb3fe2ebafa892eab36602e9d2b662e852e2f2e6a101f2e4632962e401e0d2de36fa92daa3dc42d623f412d30bfc52d0d56ba2d02a8962cf5eb502cdd2f582cc596892c90f8bd2c8fa81e2c686e9f2c67d2152c610e9c2c1dcf722bf604b62bedc5d12bed499b2bac42922b86884d2b81c94d2ab6ba272a6152ea29d24c5a29711cf928db897628d3dade28a936df282ccf29
  | 6, 5 => 0x45ade49045771038450b2a4044933d16443991984438d34843ffb4be4381d9e042b3c824424c63c742163e034206346941b7ebfa4175786a41605b71411b11c14115d7944073f6904073140b40626513404ee74e4007ed9d3f8890643f082ffe3e5970593e4e12dd3e3be94d3e2a0bdf3df1cd9e3de446e63d606fa53d04789f3cdbf6363c3f75733b9019293b604aa13aa98e5f3a99a9f63a8ca0b53a3411b33a2d60763a033e9439428068392effd938a570db3825bff9380013f637b800e137b1b441379b2d42371e03d4369abe9e35b044a03596e386355dacf535001fb734de24d234b3636f34947d513420a3ab341d3c66340968ad33f2989033f283bd
  | 6, 6 => 0x5bafcfb15b49d8815ae31dc35a447da759ed9aa258ac77a9589d3e535893d61c571d5627571879bc569e725a5667bef8564a3b1355df9c2955a5db4f5567fcc15538894f5517b8c05478354d53f5ff42537eafb25364d23c534e8ae15349a122523c34614fecb16f4f81338d4f02fe524e81080c4e68cc9d4e046a534d697ca24d62a8c44d53879c4cd11b464c8dc35e4c7e0aa84c6ff7074c55f1934bcfdc944bc414b44b855e744b6edb384b5207994b2d7bb64a6f3bcd4a6e61d649c165fc4978fcfe4930dd03490e763e4905425848641878483ec74648185cbb4814260f47b9a786476d3947472c7a08466c64b6466c501545f60e2045e0947645cb12c3
  | 6, 7 => 0x7a0aec9f798014677973f53776dde016767a4c83765fc7d87508f176745ee57a745170c3744011147430727673f2e4d673687264734b4dae72ef6dca72b6b88f7285708372784a8e726e3c9d726c263f71f8361171d6aabe7181f977706b493970398cf76f24307c6e57e78c6dc09c596d7385ff6d6870fb6cf94d206cb61b786cb379da6c56b28e6b602ccb6b497c536af72fe96aa1c73169ad4ed0698fb10a698d51ba6951f9116817e30867a1d3d366e6ea5a65fcb67365711b856564ec676465af3f63c81e34634f199a62e2694361e1a54760e6a7f95f9bb6895f6456555f10a6005ebd8eca5e81508e5def63665d3819385cee54d45c6d3ef85c3738bd
  | 6, 8 => 0xbf52c642bef01767b8534478b5b90ca3b5400809b4d255c3b45f6499b1a27f24b0770b60a9d951eaa989727fa96fcaf9a51a12eaa412097ba409ce84a3def9b79eeee0999e2dbe589d2430019c2bbd189c16eefd9af18e7a9aa49e809a5827819a5580c69911120a981c269595399a9494f1f4c294da48449384806f933f6f1092a3305091fcd52f8fe485088f4176b68ece95898e9b54668e146cc78ddc239b8b3e0aac88f29b1588d7d5d1884d58cb88152f8c87dc89e385d3e8de856b869a8546f04385331d8c83c7e7a883858d7e8231a9088138f4a480a2987a808a69c07ff1b1497ef3c77e7edaa4937e5d68967c68aa637c2cfebf7ad4b3f97a3f60df
  | 6, 9 => 0xf7560a7bf652a5a2f5851674ea5557d8e84fb9e8e80808dae1ce3c1de1405b3ade7a7c51d94e2c39d5ace93ed3225edfd03fac90c74d6610c3ebe547
  | 7, 0 => 0x7d5316f07983db6076c3ff5073325e0071c2f1f07181a8e06d1977a06c631c606beaf0c06afd4fc06a471e5069fe7920688b2d3065bc51e065b88aa064fd3fa05d170a005c5297105c4941a05c0e5f605b2eac505ab6a77055e89bc05197825050cdc2204fa6d9d04f5e95404ded4320484aa6f0482ae2004715e1603bf5ba30371beab0303e9c302d47b9502d02f2d02c7e1c6029be2880263fddc0262b71c02347cdb0224028a021d7de301fde65c01ed2ce501c7bd4b01925d2d015f4010015ba7ab0146f41c01387c5e01035fe80101155700de034400d3768400c69bbc00bcc88900a8eff100a53ed9003c828f003a92930024af720019f37c0001ecea
  | 7, 1 => 0xede5bb70ebbda2c0eb3b8b70e7871670e7838700e592e150e5221f70df46e470df40d960dcf85ae0dc46a8a0dbdb3050daeef0b0d8c4e8e0d895ba00d824fa00d80b17a0d7454fe0d4b6ee40d1a20270cfdf2310cf96de80cf3f93f0ce474970c3025590c2d1daa0c0ce0890bf2f5b70be9eca30bd79f820b87a54f0b6c46ab0b59fd7b0b554fea0b3deecc0b0ab8450ad1cc270ab113b20a94a9750a82b9610a3643350a2e15390a200d4a0a1a17670a1099de09f1447809bde61609baeccb097f4255095586ce09503ad50945fced090ca4c608cb9ce108c04d1d08c012b308bad87408ba578e08a8c36d08a115d80883b66b08198c9907e00e0a07da2c23
  | 7, 2 => 0x174cc0431704f2eb1702826616e3f63b16c0d6f216a0d74d1682538b1664b132165cb2a916432b4615ed377415c5698315c2716215bcd8b8159e41e5159dc5ad15613a2614fa31c514eee25d14deecab14bc0a8c14bc04d614a50009148b147214093d3814005d03139ec34f1399b011138b29e3136036f6135da3ee1357233a132f6d1512be30d912b7be2112854d6e127fe5461229b727122391de11e2304811bd9242119b22471194d57e1183b7ed1182c6e9117fb2ac116a64391152080511387630112a6deb10fdcf4610cb186510873aff1082e40b0fee403c0fe2f5fd0fd56a830faf4a350f686b6f0f5e8c8c0f34ce930f1d523d0f00f3070eeac930
  | 7, 3 => 0x21701c68213b8299211f0f8f2118d8ca20ba00dc204499a9203a7a5d1fd81d741fa4671a1fa102d01f7674491f6445561f3e23d61edb94fd1ec8cee61eb747531e85d81f1e4df89f1e4340ea1df5c4f81de93ccb1dc428191dabb3e41d70514c1d64beba1d57bc371cd264771cc877551c79c3721c6686f61c379bad1c0377111bff77b61bfddaba1bfbe1051b9aea6f1b85deda1b5aa7ce1b5236211adb9ef91ac4e12f1a95b0881a9516701a67ed6b1a2e5d261a0a201f19f8581619d6e25419729319196dfa9f196c97d4191f047118fa400b18f0e8f318b26e2218aca89318a288701877b40718385eac181b6ec817f82b261796950a1783d36c17803e9d
  | 7, 4 => 0x2d1e106a2d0b08af2cf5eb502ceea4f02cbfb75d2cbb319d2cba42b42c67e4362bdb20992bc2ebfb2b7d88e72b6d142c2b3290202b1b995f2b1859872af32ce82af160712aef02c72abf74ef2aa9255c2a8f78b02a81d2442a5af2ea29f5b39e29c07ba3293c0fd528f04e5128ede44528ec52fa28da21d628ba8bb028995994282e0aca27c2cd8b27a28a2927183cec26c90daf26c8b86926b85e48269b59752693144426723f672669301d2663c3e125fd7cc625fbcffe2591c76d255cb14a24f266bc24bc32c924795acf246a0b8a23faec6c23ac607e2336a1a422e4e37422c3e5972238caec2214eb67220e8aa621f84f4421a61d022193e1a321710d6c
  | 7, 5 => 0x3783e4e5374956833727d0fc3705812c36fc3faa36f0ecf736d57b4236c90eb036c62f0a36adfd3e3668da8b3619abb13604f69035f836d035d7ab6f35cc150935c6fc2535b2022735823129351634a534bd92e334b3dda7348f27bb34824e4b346b68ca3439a9563413a168340cb4d533f283bd33949349337c49f83377b93a3355b658333fecef32f13f2732c927a1328aacd031f3ad76318e383a3117337230f1220030a10f1c309c69a1308a8d7e303adb3b300d7308300226232fc6f0e42fa60ebd2f27ccae2f20df522ed106232e8223a12e251b222dfd8d012df7aa6c2ddbe4da2dba570b2dafee422d7eac952d727c8c2d62ea492d4ca52a2d4c2e28
  | 7, 6 => 0x4b5a26174b5207994b1961f04a97e4d44a07ce474a058ddf4a04c6984910e1cf490b118a48f220d548eaf00048d891014819470e47d9b37e47ae2d7e473a6d92472dfb7b46f8474e463466834615dd3245faa5904493819644933d1643d494d443546aa64340b35a42f9159c41be98b940d524be40c0658040a3676540a1669c409f8ab4409e512f409a68f440736f5d3f6a061b3f0915563eacbd4b3e098a5f3dc733513d9545a13d051bed3ced2cc43cd3d5c83c7bdb083bd320b83a9a5db33a57ddc13a15b8653a001cf03934441438f7929f38b7381e38879a073872f208386957cf3859bf8237c4352237bda4b337bd2922379e351a3799ffed378a135f
  | 7, 7 => 0x5b351e715b29e7e65b1ccd845a7cd5d25a79a54a5a731c565a1ab87659c6666559c4b28558eb419658c7185158c2ef59583f965956f73cc156f51c3656f3bf4256ee1a71563d1d97561a4d3f55fdc57d55eaa36555cfbf36558dc71b55784b9c5562b203555672e1554b56fd54e1114054d4e52b54cd266354b9eeba5478803b54552b86530f681b52eb0073524b30b65210178d52084b2c51ff788351df53f8518fdc615144a1d5512f1eae50bc1a2650841c1b508168074fe884164fcdfcf24fb68ca54fb3e0ad4f0a1a614df51dde4deb64974dcc1b5f4dbdc7b54dabd0274dab360f4cc0f5cc4cc021bd4c9daadc4c8b61a54c87034d4bff6d424b92dcf9
  | 7, 8 => 0x71faf0d171f9882271afb552713d5d8970c6591f7079b34b704a65906fc2e2136f6efb416f508a4a6f2eb18f6eec8df16ec61ca46e9007ec6da404a86d72199c6bad69396af00c856ac5079d6a161b4269b46fdc6944a1726940c098693978f967fac0cc67cd5c8c677c92b9673fb35a6722c013670eaf4a664606fd662141df655c4e5a652e1b4b647868ef6453730a644d283363494b85633467b462bc2e5c6290ae3f62626a1b6245d47961adab5f61546abb609ba3ab608375a06054853360431aed601407685f5776295e38bf355e2b0c335e0d6a655dfc82eb5d9f04085d4940445d44ea225c8c99095c6ba17f5bc465f75bbd4f985b96d7675b62bd44
  | 7, 9 => 0x8f93f4a68f577a9f8f1a9f138e9106df8e3d634f8dc02d048d8b33df8d8425078cfb942e8b8fb9c58b76b0558addff2e88f6710c888b0dc6874a584a869ca76286412037862158b08569583984e442d8838cae8a83365d708315c73282b0af5c829ec2148232e66481c08e9b819b4b0880c5100980a2987a7f6227847f5292427f348d087eed37017ed849657ea322ca7e62f7477e020ade7dc7732a7ce0be447cafc4267b9edc3f7b1dd25f7ac5765179fd2fbd79ccb1d778bfd33b789e7b0c789571ab76c3c046768b9554759c7fcf755c77a174ad243074ab23bc7413256c739ea51373716824735c9f7f73372e1872b32c5e7292923472803bf771faf6d8
  | 7, 10 => 0xbb806acdbb151e4fb8852f28b6eca848b58df277b34d471eb2e14a9ab23ccd8fb1a60c98b18896bbb1612315b1514e89b03b1c5faf81c9c5aedd696eae6c4ac7ae448bcfad7136f2ad09eef0acd99b96ac0816faab49c28aaab955c8a99d6bb8a76b4f4da6ff52c9a6b0199ca5b25248a5ac6c54a4428a2da3aa8a42a39dd200a333f748a24ca910a21537d7a1c22db6a17d8c32a0ba24479fbed9729f67cab99f219ef39e2dbe589e21ff889d4e037f9cee05e09cc04a059bd8d4009b9703f59b0132a19ae77c9a9a9d4eb7993a663298bf09c9979e78539758a826973426a294f6110d94d07ba6934ff48a93119f50923d5120923b94a0920c34149039535c
  | 7, 11 => 0xfea4321afb10cafdf6f4507cf41c0488f2091ed0f0ba83bfe542f83be4e6c288e4c24696e4a90531e4844c2be458c67ce398d376e16004fede91cd35dcb6f972dc8b994adbff3966dbf54096da803c01d809fbf4d32f5de1cdb9bdddcd197cd1caea07e8caac0d7dc48380a3c1ce844cc0a7fd53bef87afebc1d1430
  | 8, 0 => 0x268e2ccc2664b3212595651925029ba324c639ab24ba3ed621f40ce01fe30b431eb180c41dbf2e791d3ebfa81d291e511d0c61251c9e7def1c1a73291c1160c61b9b06e31ae5543519b78031196939d21957081118ed5c08186b8f5c180f157b16ed244d167ebc1d161ad8331512820214b7efae147387c8140ddc32131d3b5412b5374511b6e00f108a262d10739a891053e424101b3e7b0f52f7e70ecd7e060e9187990de1f81f0d7b98300d4c5b2b0cc27f900b6549f70b54aaed0a9f6c030a4a180909efeca509d69a71093db68008692cc3070102910700687906d33f7406940e5505a02dba041be4ce02c7e1c6022dc36b01dd076b01c0cf2f01737d88
  | 8, 1 => 0x65962e4f6438425e63ce023661d112ae6163b4a360f5b64260c081b76091d25860548533603fd0126001d5a75ebd6c475e4e7aea5b1760205a0f56b159bf3e1358bcfd2355fdc57d552e066a5514da2a54552b8653e9ff78526f455b52143c335111b38450d632f74c8d80f44b550f7149af1127479295b946d9577144cbe2bf4433319843cb072843a4cbbe41e4c45340fa3842409f8ab43f521ef63d41059b3c79d3023c05e1c63bd5fbc93bcc4b8e3a9cdd1a3a2919be38f6b3ae3889bf7236fa74a83578c84e34bd92e333c0c9003357dd273265f799321505a5315f0dca3069bd2d30452eee2c9d909e2c8c608229ac839628a5bcb427928aca26c74c06
  | 8, 2 => 0xf5b49804f3c7c4c5f05ab396ee12c54dd7a32b09ca5896e9c634e73dc3101f35c088584abfb0bb14be769f18bd880469bc41653bbc1d1430ba11faf3b9046fc8b7f96484b1838f47b03b1c5fadcd7c31ad7136f2acd99b96a8aceb64a6ea9da8a38fee89a039bc459dd97e959cee05e09b0132a199661cd8984600d195feb81b95546bd09477c98791505196911bcb61906c6bd98ed4acb68d8425078861fe13881c49d6868841c1860042dd84fccbd184013fe7816c4ed8813e6f728128f3f380067e948000379c7c3a52057b9abeb87a076bf276b73a4770227bd66ea16f056d7b8cdc6be3cd786afb3f026ad542766986998d6952e2d9690b818467108e52
  | 8, 3 => 0xfffdfc59fc4e4806fabb6945
  | 9, 0 => 0xee12c54dd43a869fbc1d1430b40748eeb03b1c5fa423463077cbd18269904ec946d957713f5575473e51fe3b3ba45360358f846f242a74e019570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccffccffccffccffffff00ff00ff00fcfcfcfcfcfcf0f0fafafafafafafafaffffffffffff0000fffffcfcfcfcfcfcfffffafafafaf0f0ff00ff00ff00ff00
  | 0, 1 => 0xf0f0f0f0f0f0f0f0ccccccccccccccccffffffff00000000fffcfffcfffcfffcfafafafafafaf0f0fffffffff0f0f0f0ffff0000ffff0000fffafffafffaff00
  | 0, 2 => 0x333333333333333300000f0f0f0f0f0fffffffccffccffccaaaaaaaaaaaa0000fffff0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffeeffaaffaaffffffccff00ff00
  | 0, 3 => 0xffffffffff00ff00ffffccccffccccccfffffffffff0000000000f0f00000f0ffffcfffcff00ff00ffaaffaaffaaffaafcfcfcfcfcfcfcfc0000000f0000ffff
  | 0, 4 => 0xfcfcfcfcfcfc0000ffffffaaffaaffaa0f0f0f0f0f0f0f0fffffff00fff0ff00fffffafaffff00000000000f00ff00ff000000000f0f0f0ffffffcfcf0f0f0f0
  | 0, 5 => 0xfffafffaf0f0f0f00505050505050505fffffff0ff00ff000000ffff0000fffffffffffaffff0000fffafffafffafffa00ff00ff00ff00ffffffaaaaaaaaaaaa
  | 0, 6 => 0xfafafafafafa00000033003300330033aaaaaaaaaaaafffffffffffffffff0f0000000000000ffff0000ffffffff0000fffffffaffaaffaafffefffefcfcfcfc
  | 0, 7 => 0xfffcfffcf0f0f0f0ffff0000000000000055005500550055fffff0f0ff00f0005555555555555555ffffccccccccccccfffffffcffccffccfffffafafafaaaaa
  | 0, 8 => 0xffff00000000fffffffff0f0fff0f0f0ffffff00ffffff00fffafffaff00ff00ccccccccccccffffcccccccccccc0000ffaa0055ffaa0055fffff0f0fffff0f0
  | 0, 9 => 0xff03ff03ff03ff03f0f3f0f3f0f3f0f3fffffafafafafafaffccffccffcc0000fffcfffcfcfcfcfcfffffffcfffcfffcfffffffcffff0000000000ff00ff00ff
  | 0, 10 => 0xfafafafa050505050000000000ff00ff000003030000fffffffcfffcfffcff0000000c0c0c0c0c0cfffafffafffa0000ffffffffffccffccffffffccffff0000
  | 0, 11 => 0xfffffffaf0f0f0f0fffffafafffafafaffaaffaaffaaff00fffffcfcfcfcf0f00003000300ff00ffffffccccccccfffffffffff0f0f0f0f0fffafffafffaf0f0
  | 0, 12 => 0xffcc0000ffcc0000fffffcfcffff000000000000ffffffffff00ff00ff00f0000005000500050005fffffffffafafafafffffcfcfffcfcfc000000ff000000ff
  | 0, 13 => 0xfffffff0ffff0000fffffafaf0f0f0f0fffffafafafa0000ffffffffffcc0000ffffffccffffffcc00000f0f000f0f0fffffff00f0f0f000fff0fff0fff0fff0
  | 0, 14 => 0xf0f0f0f0ffffffffaff00ff00000000ff000f00ff5555555555550000fffff0f0f0f0f000000003030f0f0f0f000000330033003300000000000fffff
  | 0, 15 => 0xfafafafaf0f0f0f0ccddccccccddccccfffffff0fffffff0fffcf0f0fffcf0f00000f0f0f0f0f0f0aaaaaaaaaa88aa88fffefffeffccffccfffffff0fff0ff00
  | 1, 0 => 0xffffffffccccccccccccccccccccccfffefefefeccccccccffffffffffffff00ffeeffeeccccccccfffafffafafafafaffccffcc00000000ffffaaaa00000000
  | 1, 1 => 0xffaa0000ffaa000000000055000000553333333333330000fffffffcfff0fff0fcfcfcfcfca8fca80303030303030303ffffffffaaaaaaaaf0f0fffff0f0f0f0
  | 1, 2 => 0xffffffaaaaaaaaaafffffffffcfcfcfcfffafffafcf8fcf8ffffeeeeccccccccfffcccccfffcccccffffffffffffccccfcfcfcfc00000000fffffefecccccccc
  | 1, 3 => 0xaaaaaaaaa8a8a8a8fffffafafffffafaffaaffaaffaafffffffffcfcfffffcfcfcfc0000fcfc0000ffff0000ff000000ccccccccddddddddffffaaaafafaaaaa
  | 1, 4 => 0xffff00000000ccccffeeccccffeefffffffafffafffa0000005500550055000300030f0f0f0ffafa0000fafa0000fafafafaffffffff00000000fafafafa
  | 1, 5 => 0xffccffccaa88aa88ffaaffaaffaa0000fffffafaffaafaaafffefffeccccccccfffffffffff0fff0ffffaaaaffffaaaafffafffa00000000ffff0000fafa0000
  | 1, 6 => 0x330000ffffffffffff0000ffffffffeeeeaaaaaaaaffff0000ffffffff00000000ffff0000fffefffefafafafaffffccccffffccccffff0000cccc0000
  | 1, 7 => 0xffffffaaffff0000f0f5f0f5f0f5f0f5ffff0000fffc0000aaaafffaaaaafffaff00ff0fff00ff0fffffff00ff000000fffcfffc000000000f0f0f0f0f0f0f00
  | 1, 8 => 0xffffffffffaa0000fcfcfcfca8a8a8a80000005500ff00ffffffaaaaffaaaaaaaa88aaaaaa88aaaaffccffccff00ff00fffffcfccccccccc0003000300030003
  | 1, 9 => 0xfcfcfcfcf0f0f0f0fafafafa00000000ccccccccccc8ccc8f5f5f5f5f5f5f0f0f3f3f3f3f0f0f0f0fffffffffafa0000fffffafa00000000fffff0f000000000
  | 1, 10 => 0xffffffffffff5555555555555050f5f5f5f5f0f0f0f0ffff0000fffa0000fff00000fff00000000033333333333300000a0a0a0a0a0af5f5f0f0f5f5f0f0
  | 1, 11 => 0x555555555555fffafffaaaaaaaaafffefffefffefffefca8fca8fca8fca8ffaaffaa00000000ffff0000f0f00000ffffffffffaaffaafffffffcfcfcfcfc
  | 1, 12 => 0xffffff00ffccff00ffffff0000000000ffffffaaff00ff00ffffcccc00000000ccccccccffffffff00000000fcfcfcfcfafafafac8c8c8c8fffffff0fff0fff0
  | 1, 13 => 0xfffffafafffff0f0ff00ff00fffffffffffffcfc00000000ffffffeeffccffccaaaaaaaaababababffff0000ffaa0000fffefffeffaaffaa000500050f0f0f0f
  | 1, 14 => 0xfffffffafafafafafffffffafffffffafffa0000fffa00003333333332323232ff55ff00ff55ff00fffcff00fffcff00ffccffffffccffff0000ffcc0000ffcc
  | 1, 15 => 0xfafaffff0000ffffffff0000aaaa0000f0f0f0f0f0f0f000fff0fff000000000000f000f000f000faaaaaaaaaaaaa0a0aaaaffffaaaaffff0000ffaa0000ffaa
  | 2, 0 => 0xfffafffafffafff000000000005500550000aaaaaaaaaaaaff00ff00ff00ff0f0505050505050000ffeeffeeffaaffaaffffffaaffffffaafffffffffffafffa
  | 2, 1 => 0xccccffffccccfffffffffffafff0fff0aaaaaaaaaaaabbbbaaaaaaaafffafffaffaaffaacc88cc88aaaaaaaabbbbbbbbfefefefeaaaaaaaac8c8fafac8c8fafa
  | 2, 2 => 0xffffffffffeeffeeffeeffeeffeeffee0000fafa0000fafafefefefefefefefe0033000000330000fffc0000fffc0000ccccccccccffccfffffffffffffcfffc
  | 2, 3 => 0xffaaffffffaaffff0000ffff0000ff00f0f0fffff0f0ffffcccccccccc88cc88aaaaaaaaffffffffffff0000fcfc0000ffeeffeeaaaaaaaa0000000033333333
  | 2, 4 => 0xffff0000ffff0f0f0000fcfc0000fcfc0000000000330033ff00ffffff00ff0000000000000000ffccccffff00000000ff00ffffff00ffffffffffffffffffaa
  | 2, 5 => 0xcccccccccccccc00ff00ff00ffffff00ffffffcc000000000000050500000505fffff0f0fafaf0f00033003300000000fffcfffcccccccccccccffffcccccccc
  | 2, 6 => 0x333300003333ffffffffffffaaaafffffffcfffffffcfffaaaaafffaaaaafffffefefffffefe0000000005050505fffffffffffffff00000fff00000fff0
  | 2, 7 => 0xf0f0f0fff0f0f0fff0f0f0f0ffffffff00000033000000330000000055555555aaaaaaaaaaaaaa0000000000000f000f0000000000003333aaaa0000ffff0000
  | 2, 8 => 0xffffaaaaaaaaaaaaffffaaaa0000000f0000000f00000000fffff0f0aaaaaaffaaaaaaffffccffccfffffffff0f0f0f0f0f0ffff0000555500005555
  | 2, 9 => 0xfff0fff0ffffffff000000ff0000ffff0000ccccf0f00000ffff0000ff00ff00ff0fff0ff0f0ffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x502410074018180a0440180802004
  | 5, 0, 0 => 0x28121a0009d40003130181c2550000c4807078494000a1181c0012500028120e090894001f04830242150000c400700049400030f878340f500074000e090714000a0486c3419500028000e0906140003000482e1650000c2a0607851400030304c0e1250000c2210078394000d04830000b5
  | 5, 0, 1 => 0xc2600090d940003098101c2950000c0c0f070d54003406890321250000c0c2a07839400030981c001250004c0019090cd400070003c2432500028622d04839400030801c1e1250007c12301784940003098001c2e5000285a0e090b14000a158a8000e5000284604070a540003140001c165
  | 5, 0, 2 => 0xc042000049400030104c340050000c7c00028114000303008261250000c2628070a54001f05024323d50007c142a070b1400031e01c1e1250000c2a06078ed400131d000243350000c261a00065400031c8b41e1250000c70130003940003098482e295000082600090cd40009000dc1c215
  | 5, 0, 3 => 0x18260e090cd4004707838242950000c3e460d039400030104c001250000c0c280383d4001f0501c082c5000348a40060a94000a220101c2c5000181e43090cd400060790824335000348200078394000d12100340e50007c14091505d4001f048fc321250000c263a0d0014000d00014082c5
  | 5, 0, 4 => 0x34124f270494000303038282550000c9a00070594000310068000e50007c980f090b140003030dc1e0e50000c0c1a079094001f0492c7e1250000c94060784940024078382433500080000e090cd4000a0486c340e50000c2600138494000a2481c001250004c3400070cd400030783828485
  | 5, 0, 5 => 0xc04280003d40006078482e3350008c0004070854000a00064245550000c2a060d03d400030f8981e0e500028125400049400030383c244850000c00120b14d4001f049481e0e50002892000c8494003a140001e3350000c201a07839400130003824335001443e50078494000a11868000e5
  | 5, 0, 6 => 0xc1428000654001f049302425500024880e090854000a118a8000e50000cb813000494000307048521650002812190916d4005a238001e1250000cb2000c8494000d04960001950000c320f09121400090015c1e0e50002812070215940003030681e175000287809038494000a228f01c125
  | 5, 0, 7 => 0xc2664070494000305018080e50007c14090718d40006070484a335001881409220394000a0003824555000284607000114000d229848c125000348c0e0918140003031741e0e500164000e090cd4000f07048903350000cbe1a00039400032f118000e50003412072e8954001f2c824080e5
  | 5, 0, 8 => 0x7c122a178394005904838245650000c261a00109400030302c1e0e5001b03e6b078494000303038242550007c1409060a94000a04838245b50000c1e0e091214000300038246a50000cd2680704943e0a0481cce0460000c044d0003d4000a33038242950011c000f07051400090001408655
  | 5, 0, 9 => 0x198000e0908540003398001c1250000c000e091c9400030303c24715000e88e0007849400030986800175001141e0e091c14006f00038242150000cdc0e090a5400091f81c245650000c0413140014000a0d838242c50000cda130003940047038001e1250000c0c4d07839400470003c1c3b5
  | 5, 0, 10 => 0x28127922011400033c04c1c1250011c000f070d5400031d0a000255001148c0e0919540000070484a3250000c000e091dd400470003c1c12500028ec09020394000d20038247550000c260e091214000301134260050000c0c0f071d1400062383c1c125
  | 6, 0, 0 => 0x34121a0003cfcc00018e87c000909580003031a01e0e0930003e0a3e8241c1263603412000203c1ce000683c1c14148b18000d098241c3b14b0001a40048305400600034127c000101cc000f82880090d0398000007048587b32b000140d048000a1260000c0c280003c1cc000f8280004070b18000d038001e7a1630001a090d00084256
  | 6, 0, 1 => 0x281a660006424c000f834260903849800090003c1c3532b0010803098001c12600035061a0003c58c0006998340007839800031f174000f0730001a090003824776000341282178001cc00068240019090598001f0481d020407b00006800783824296000240e001d894cac0022900d00e091958000900010fe0e32b0001a1514024000f6
  | 6, 0, 2 => 0x22500090783852c00068189a130483980034168241e0e0930003e0a0480008176000001e0e170b0cac0006808120009059800031f03c1c122430001a09078382475600034120007838c6c00068240019440498008704a04001212b0001a090003d0c1260000c261a0003824c00068980c09078398000d002141e121630001a3a000484a2c6
  | 6, 0, 3 => 0x341200218484ac0009824001909195800030303c1c122430001a100483824256000003e091f81c24a000187c122a078398003e00038242519b0351820048001c1270000006130003876a00068240e0f1d9598000305000080e1630003e0a34038242c600034121a0022c1ec0006974000f070b18066205100000e0938001a00078ed142c6
  | 6, 0, 4 => 0x34b2000704858c0001834000e0905980009498001e1232b000060a1f000080e60000c9a13048001cc00068181207078ed8000d04810fe0e14b00124030303c1c1260002400910704842c0006a4012000203d8000d07838242c2430001a09000385c216000347409000482cc0006a3c000f07239800000184c0e000928001a090d0001e8d6
  | 6, 0, 5 => 0xc0c3e070484ac0006800320f1e8b1800031f03c1c3b14b0001a980481c000f600024000f0b8b8cac0006a5c12000c83d8001f068240e3b12b0003e090006424216002581a090d83c24c0001934260007839800093203c1c1232b000000a048004e12500008260900048cac00068252a000783981a94049a0000f093800080f070a458656
  | 6, 0, 6 => 0x34124c000484ac000182812000205d8001f05024d0120bb0001a0902038522160000c149e000101cc000683c1c2e148b1800030f9ac1e0e0930001a26048001e0e60003c2417148b0cac00068253a00078398009c0026c1e1232b000061f4d01c1e1260000c7c1a000384ac0006824080f071218000d04801321212b0003e690483c1c126
  | 6, 0, 7 => 0x3412070004946c0006914800c340498000d04a0c000407b000060d140001c2560000c3e450203c1cc00068181c12128b183e0d0481c08a207b8001a09078482e4860002400a10783940c0006824180007a7d8000d09824321214b00012000203c6c6560007c120c07848cac00068e85009000958000d2c824000407300034000c83c58656
  | 6, 0, 8 => 0x34880f0704858c000187c8a0f0905d8000d049a0ba0f0730001a2a0003c2e2c600034a0000c83c24c0001a68000e090958000d52818120f0730001a090003c5c366000340c090783948c00069153419078498000d04868001910b000061f0481c080f600028cc090006424c0006824000f092358000d0a818121212b00006000783824486
  | 6, 0, 9 => 0x34263a0484852c000f8341e121b0b18000d04ab0340007b0001a9c4d83c242960000d56400003824c0006818120e0905980003052a800040730001a090785c5c2960000c12000c84842c00050b48009070498001f048a9520f0730001a9e540001e0e6000a012070003ccac00420348068070498000a04800080e53b0001a1a0003d4c2c6
  | 6, 0, 10 => 0x342609000387ac000682564070003d800090d0001e4232b00006060003824256000340c090c83c76c00068fc0e00090b1800030684c1c1214b000001d2283c1c1250000c1200070482cc0006ac4ce00090958000d58ac0340007b0003e0a0481c321260000006130006424a00068255e00090958000d04ab8001907b0001aad048001e0e6
  | 6, 0, 11 => 0x354a090003c1cc005b01c000f0929d8000d048001e0e523000061f5501c1e12600028de090003824c0006ad4120f070a58001304868000e32b0001a1504800242560007c1a090203c6cc000000c04130004940009000dc1e0e32b000000d229181c12500034bc090003c1cc000f8343419078b18000a06824000e31b0016800070484ab36
  | 6, 0, 12 => 0x341200070482cc0005024000407159800000184c74000928001a090d2ec1e0e60000c0cba0783824c000187c121a079098001f04ae40e0f0930001a090003824b8600090120f07048cac000481d020f091598000d0003d4c121630001200070504a6560000c9a3e0003c1cc00050341200428118000d048fc0e000230001a070003c24b76
  | 6, 0, 13 => 0xc1a060383c24c00050240e00021958000d04831840f0930001ac10483c2429600024000f09300cac0001900000e090858000d048009c126030001abf0d000320f60000c1a090001408c00068017c0f070b18000d268001e0e1630001abd060001e12600034000f072f058c000f83450090383d8003a0003c242c32b0001a49060001e126
  | 6, 0, 14 => 0x345009000384ac00069b812070004980096002441e12163000001300038243350003400c60784858c00068241e0e093158001f06b10120707b000060d4c0001e0e60007c1a090d03c84c00068240e003d0958140d0486800194db8001a070003d862c60003426090004914c000f8240e81090958000d048c0000f0930003e0a06824540e6
  | 6, 0, 15 => 0x7c1207078eccac000682400cc078398000d04801961245307d94090003c1c12700028126807048acc0005034120c1500180003098241c1214b00006c9000101e0e60003474090003c5cc00018f8000f070f58000a640001c1216331c14090d0001e0e70000014090d83824a00068241c14128a58000d01024000f1db00014090380122126
  | 6, 1, 0 => 0xc14400003828c0006824ba00070958000d000659e121630001c12128a4586560000006200003824a00068a01219078a58000d15868000f0730000c0f07048586560000006060983824a0006b10120007095800620481c00ce07b0003e8107838242c60003412830d0004ac0006824540007b3580000018181e42092800d80d358001e126
  | 6, 1, 1 => 0xc8a060783824c0006824340007b498000d048382425243000061f049301e1260007c12810203c1cc0006824000e0b3458000d048a85e0007300000031203c1c1250007c140d0481c08c000684c120e090a5800000508c000e0928003e095c8641e126000280019090b0cac00018f80004079098000d04801a00e173000140d04910080e6
  | 6, 1, 2 => 0x240012128d8cac006c83412830003d8000d6c164120009300012002703c246560003400040790858c00018181207078498000305114001909300006000203c1cd7605034128f0006424e0006824000f073598000a33024000e0930001a0900011aa0e600035a8000203c1cc0022b4c1e0e0919580003098f8000407300014096703824296
  | 6, 1, 3 => 0x2800046703858c0305224800007049c000d04b7400dc07b00012120b894526560000c3e09038484ac005899c000f09195800000003c1c12192800061f1d0001e1260003426000203858c00068e8000f090cd8000d04a0c001212b000061f2283824256000003e6f0783824a0044b6c000f070b18003406b680004073000060d030641e126
  | 6, 1, 4 => 0x1881a230003c1cc0001834741a0003d800090003dc6127130001a09560a8000f600054120007848cac00310255200078398000d5882400e107b00006e00303c1c12600034120007095bec0006b78000f070b18000a0686424291630001a6123024001260007c1a092603c24c000684c120c000498000d3702400190930000003098001c125
  | 6, 1, 5 => 0x3412e90d8641ec000007ca007078494000d03024341907b0003e0d048484a3660007c1a092703c24c0006824000e093a18000d73824340f07300006e6000101e0e60007c14090d0641cc0006b94120407839800c70f824340f07300000031d0a0000f50003538090003d3ec0001b900004078398000d08824000f07300006060783824336
  | 6, 1, 6 => 0x34121b0383c24c0006bb1ca0907849800031f030000f0930003e0d0a8241e126002101409000101cc0043b90121a0003d8000d04800320f75b0008e3e0003c1c1260000c0c090c83c24c000187c0c0f0704980003700001e0e09300012070003cf4656000340c0f0704866c0001b94000f070498000306808000f09307c1a097501c1e127
  | 6, 1, 7 => 0x34000f071d058c00018f800040785d800036403c1c1214b0001a06048641e12600310120007838cac0006bc4000f093c18000a04910000e0930007409000484a65600025061a0003ccac00018f8000f071d18000d030e8121a07b0281aef04800080e70002812ee000101cc0011800080f071958009676824000f0930003e0a048001c2e6
  | 6, 1, 8 => 0x3446040783852c00018281200070b980003130187c0f0730001a9404800080f60021014093403824c00018293000078398000907838244832b0001a0204868000f600034123f000101cc00068001e0e092dd800000f828120c0928001a090d3cc1e0e600034000f0704830c0004974000f071958000d1304c12000730001a0979068320f6
  | 6, 1, 9 => 0x342a26030241ec00068003288090b18000d2302400040730001a3c049a01c1260002812000c84866c00068980c0f070b1800031f000841212b000000f070d45865600035ecf50003c1cc00068e81212128a5800060483c1c1219b0001a3a04868000f6000a8000f070b0cac0001818800f07049800030f824ba0f0730001a09000101ef46
  | 6, 1, 10 => 0x7c120f090d8cac00448240e006703d8000d048001e1731b0001a0007839f2f86000344c060483c2ec00069148068070ed8000d348240019093000062d0003c1c1260002454000785ccac0006bdc1200078398000604838242532b0000600070484ad76000345009060001ec00068245400070858000a6482400040730001a0007838c62c6
  | 6, 1, 11 => 0x280004070b14ec0006824000f073ad8000d6d0001c120e30001a0c150001e2c60000c26000203824c000000cb200070494000d04ba4360f07300014400003824336000247e0700048cac000000c1e0e091214000d0a898120007b0001a09038001e356650341207000101ee000f834540f070b18000a0682400197d30003e0a04830d0126
  | 6, 1, 12 => 0x7cb2090783824c0006824000f218518003e0003c1c1419b0001a000c848582160000c26000783828c0006914800e093ed8000d0d0002e251630001a69200001c1260000c147d0003824c00052d012000c84980000018181c1212a834dc09340001c127000357e2a0003c1cc000f834122a0785d8000a06800081716300012000783824706
  | 6, 1, 13 => 0x3400fd0704858c0005320120e090a580003348001e0e0930012c094883c242960040012a90003c1cc0006801fe04078398000d048001c7412b000000f21048586560003554fe000384ac00018f800fd07049800800003c1c1219b000c40a048019c0e60007c1a460481c24c0004bf0000e090858001f069148c0e09300080da0003824656
  | 6, 1, 14 => 0xc26070003c24c0006824a800078498000d048001e0e81b00014090c84852656000741a450783824c000f8247e070784980003098001e0e1db0001a970003c1c2c60000c14060783824c000f83413020383d8001f06c051e0f07300006800d0001e0e60007df80f0704858c0006901b40e090a58000d0304c1207093001080d230001c126
  | 6, 1, 15 => 0x3413070003c1cc0004b6c000f074198001a0003c2e2c32b000063e570001e0e60007dcc090c83c24c000f8241881078498000007838590532b00006260303c1c1260003413040783824c00018340413000498000d080240e0f0930007c070003c243360003412000790c76c00068a012000b8958003e0003c1c3b19b0003e0d048681e8a6
  | 6, 2, 0 => 0x2d00e000784966c0006824000f3f0f58000d229181e0e093000120007838e865600034263a0486800c0006a7034004d83d8000d048001e0e1ab000140d04990321260003404200480024c000680826090d0018000d04830010907b0001a000783a102c60f82954093403824e00068387625148b18006c06ac4000f0930001aae0003c1c2c6
  | 6, 2, 1 => 0x35a6000704838c00068e83400078b1800340184c000e09300000470003c1c125000003e0a0486832a00018e87c1a0003d800130003c1c1219b000069a000641e126000340c190784858c001d0f8000f090cd8000d0481c000f853000061f201a01c1260000c7c1a000641ec00018187c190784980003068901e0e09300006000783824326
  | 6, 2, 2 => 0x342a06048681ec001f0001e0e090cd8000a068240017173001560d229001c1260007c1409150681cc004d0001e0e090cd800c8048001c1210b0001a09060001e63600034cc0f0704852c00048001e0e8619580009060a8000f32b0001a0985800320f6000187c0f0704866c0006aa91e000c83d800030304c1e0e0930000659228001c126
  | 6, 2, 3 => 0x142d0483824a000196412000704981b0e048001e0e0938001a090003c86356000f8000f070d466c00068245400079098000d2f82434000730016c00070484aa7600034806807048c0c00640001e0e090cd8000d048001e0e86b000060a1203c1c1260007c14091503824c000f828120e093ed800031f038242514b0001a9e7a8001e0e6
  | 6, 2, 4 => 0x5b2d0000f070498000d04948000f07300012470003c1c12600034000f4c84858c0001890000f070498000d238001e0e09300006470003c1c1260000c14000704838c000f8288a40070498000d0104c5009003000000f07049ae3360011c000f0704866c001a07c8a0f070498000d0003c1c35163000063e0003c1c356
  | 7, 0, 0 => 0xd120d550001e0e7001881a090d0001e0e70003440090003c1c1270007c12000783824a770000c1ab1038001e1270003404091f0001e1270000c1a090d0001e1770000c3e093403c1c12700224000f070485865700034500900038242570002400190784914657000349a09000101e0e70003426090d0001e0e7000003a090003c1c12600000140d04800248a6000340c130483c1c127
  | 7, 0, 1 => 0xc803e0003c1c1270000c26090003c1c1270031c1a090d0001e0e70002418070003c246570000c1a0007838242c7000281a4504800080e70000c1a9a0003c1c127000281a070003c242c7004401a09000641e1270000c3eaa0003c1c12700188140d048003212700034001907c3c242c7000001a46048001c1260003554000783824337000001a280003c1c2c6000281a0007838762c7
  | 7, 0, 2 => 0x1a50038001e126000001a26030241e0e60003412194883c242970000c1200078382865700034fa090003c2417700024000e09094586570007c1a28048001e0e7000281a093203c1c12700034000f070487a2c700248120007838246570022412000203c1c6570003480090d0001e177000001a2d0483c1c12600000122a0003c1c656000247c000783824337000281a090d000320e7
  | 7, 0, 3 => 0x2241a090003c1c2e700024000e09094cab370002400a10203c1c657003b8000f0704858657000340e670003c242c7000340c091f0681e0e700068000f070485865700034120c890001e127000001a090003c1c636000349a28048001e0e700034120007c441c127000240e810003c246570000c1409000641c127000340c3a048001e12700035680007838242c700034121a0003c1ca77
  | 7, 0, 4 => 0xf070ec586560000c1a9e0003c1c127000340e00078486c2c70003412000203c1c3d7000001a090010824256000d0063e0003c1c127002241a0f07048522c70003480000783824b3700034d6070003c242c70f8348ab10483c1c1280003412190784914297000001a28048001e176000247c00070484a6570007c1a450483c1c3b70000c1a060003c1c127000341207000119c0f7
  | 7, 0, 5 => 0x1a09003841e0e600034120733800080f70003412070026c1e1270002434000203c1c65700034121b000641e127000281a45049a01c127000356809000101e0e7000000e00078485865600024320f07048526570007c1ac4048001e0e7002c4000f07048586570000c123e0d0001e0e70003412f2000641e127000001a0900214080f60003412070003c2513700034000f71838242c7
  | 7, 0, 6 => 0x2241a090003c243670000c1a28048001e0e70007c1200078387665700034000f0704859157002481a090783824297002241a090203c1c29700034d60903800080f70011412000c83c2465700034d000078482e2c7000d01a0007838242c7002c4000f07048cab37000281a090045032127000341200078486d1370031c1a090003c1c1270021d62090003c2465700025dc000203c1c657
  | 7, 0, 7 => 0x45c1a090d0001e0e7000001207000101e65600000140d000101c2c6000348a0007838241c7001441a098b0001e127002c412000203c1c657000281a0900064242c7002241a9e048001e0e70003412000203dc60e7000001a660003c1c1260000c1a090783828297000001a0917868000e600034120e09094522c7000348a09151a01e0e7000341207000101e3670007c1a090601c1e127
  | 7, 0, 8 => 0x3562090003c1c2e7000281a091f00032127000001a098c8001e0e6002241a090d000320f700034123e070484a29700034000f07048591870003412070003c241c7000281268000382465700035ec09000101e0e7003641a090d0001c25700034121a0003c1cb37002101a090003c1c3b7000003e0d048a81e0e60000c80c80003c1c127000001a26048001e0e600034120007838761c7
  | 7, 0, 9 => 0xc120007838245670002454680003c1c657000001a090003c248d600034131a000641e1270007c140d04800080e70003412fe078382429700035620f07048522c7000001a1a000384a2c60003412dd000101e0e7000001a09038001e2e6002d81a00070484a2c70007c1a1a07838242c7000001a0f070ec522c6000348028048001e0e700000a209408001e1260007c1a0903a041e127
  | 7, 0, 10 => 0xc120007838766570003412680003c1c6370000c8a000783824657003641a090d0001f1c700034340007c3c1c2c70003412000203c1d187002ac1a450483c1c1270000c14090003c84127000353c090d0001e0e70000c1a092e8001e0e70003412a9000101e0e7000001a09060a8000f60021c1ab10483c242970003412000203c1d1b7000003e0a048681e0e6002a81200070484a657
  | 7, 0, 11 => 0x2241a098b01c000f7019443e090003c1c12800034128100038242570003562090003c24367000001a09178001c12600035380007838242c7000023a0f07048586570000c12070003c246570003562090203c1c297000001a090003c76366000281a240483c1c127002d012000783824b3700000140d04800081760007c1a090d0101e0e700025a6000783824657000340e000c83c242c7
  | 7, 0, 12 => 0x1441a0007838242c7000003e0d0481c080f60010012000783876657000341200078385c6570011480000783824657000001a090d0002e256003641a090003824257000341321000101e0e7000001a40698001c1260000c3e090003824257004801a090d0001e0e7000341200070484a337000363e1a0003c1c2c70007c1a45048641e12700000063e000382425600034120007838251e7
  | 7, 0, 13 => 0x3590090d0001e0e7000281aaa04800321270007c1a09060641e12700034128f000641e127002ac3e0d048681e0e7000355409070484a29700034000f91038242c700034000e7c8484a2c7000281a090003c841270000c140d04800080e70007c140d049a01c127000281a4000038242c70003562090d000320f7000341e0e090a458657002d012070003c24657002ac12000783824657
  | 7, 0, 14 => 0x363a0f07048522c70007c140007838242c70003412040783852657004401a090003c1c12700034120007838252370000c1a090d0001c257001441a09000101e0e70007c1a09151a01e0e70000c1a090783876297000240e0007b8c24657000281a13048001c1270007c12000c83c246570f83602450483c1c12800024000f0704914657000001a090006424216000001e0e0935c58657
  | 7, 0, 15 => 0x3480090783876297004801a090003c1c1270003412070003c2525700034120f0905c52657001881a09150001e0e70003412ee000641e1270025812000c83c246570503412a80003c1c128000348a008e83c1c1270000c3e0d2283c1c1270003413240003c1c127000001a09000382416600034127c0003c1c127002101a09000641e1270000d90090003c1c1270003412070003c24c07
  | 7, 1, 0 => 0x26090003824656002241200070484a657000340019078485926700034120f0704914297000d0140d04800080e70007c1a452003c1c127000344609000101e0e70000012000790824656000240e0007c6c246570000c1ab10d0001e0e700034121a000641e657000001ab1580001e1260003412000203e1e0e74b0281a40048001c128000342609038001c1270f83480090d03c1c128
  | 7, 1, 1 => 0xd190090003c1c127003641a090003c1c3d70002812000203824657000348a090003c248a70fa1c1a450483c1c128000003e097e03c1c12600034000f94038242c70003412070003c24d7700034121b0003c1c1270000c1a0007838241c70003474090d0001e1270000c140007838242c7000364e090003c1c1270003426091f01c00127000001a28048001c2560007c14090003c24177
  | 7, 1, 2 => 0x2101a400003c1c1270003412f1038001e12700034000f070ec58a77000281a090d0001e17700034122a004501e0e7000281a0900038242e70003568090003824257000001a00078387a2c6000001a97048001e0e60000c143e0003c1c1270003412680783824607002ac1a09060001e1270003412070003c252a7000001a09948001e1260003412f50d0001e0e700034120c002441e127
  | 7, 1, 3 => 0xc3e450483c1c1270002418000783824657000001a13048382429600034122a0003c1c2c7002241a09070484a2970003656090003c1c12700034d60903800242570021c12000203c1c6570003413160d000320f7000340e000784858a7700034120c0003c248a7002d8000f070485865700025dc00070484a6570003412073380024257000341200078486d2a7001881a0903800080f7
  | 7, 1, 4 => 0x281a090203824297000001a454d03c1c1260003412da038001e1270003412000783876fb7000001207000484a656000350009000101e0e70000c7c070003c1c12700034b2090003c1c1270003400ce07838242c700034120071838242570003412000203c1d2c7000001200070ec4a6560000c14090003c2417700029120d048003212700034120f0704852217000281a090006536127
  | 7, 1, 5 => 0x340413048001c127004c41a090003c1c1270691412008a0641e12800000121a0003c2e656003641200078382465700024000f07048ca33700034000f07048593070002400045103c1c657000348a090003e5e127000281a9e048001c1270003412ee0783824567000265c00078382465700034121a0783824567000342609000641c127000365a09038001e12700034123e150001e0e7
  | 7, 1, 6 => 0x347c070003c242c7000348a000203c1c2c7000001a09070ec4a296000001a060483c1c3b600000000f0704858656000001e0e7c84858657002d81a450003c1c127000341200070484b1870021c1a090203c1c297003643e0d048681e0e70003412b0038001e1270000014090006522126000000003098001c125000001a09570001e0e6000353c09150001e0e7000281a090d00032127
  | 7, 1, 7 => 0x34121a00065b80f7000001a090003c24d26000341207000101e2c700035f80007838242c70007c1a090003c248a7000360209000641e1270003434000c83c1c2c70003412000783825327000281ab104800321270003412db000641e1270002880c8048001c127000001a060481c1e126002d81a09038001e1270000c1b010d0001e0e70000c1a090003c1c3d70000c12ee0003c1c127
  | 7, 1, 8 => 0x348009340001c3b7000353c09002881e0e700034123e03800080f7000003e0d0481c242560000c1a4007838242970027012000c83c24657000348a00078482e2c70003413210003824257000366609000641e127000001a98048001e0e60003412000203c1c367000340413048f8001270007c1a090603c1c1270000c1a008e83c1c1270000c1a0007908242c7002581a09002441e127
  | 7, 1, 9 => 0xc1200078382465700000060d1d0001e1260003554070003c242c70003450091f01c000f70000050090003c1c6560003401140c83c242c7000281a09000642465700034120e0909452657000348a6807838242c7000001a099a0001e0e600028120007838245670003412680003c1c147050341207338001e128001f4120007838246570000c1a09000101e427000355409150001e0e7
  | 7, 1, 10 => 0x7c1a7d0483c1c127000016c000783824a76000341268000382421700024000407838caa07050355409340001c1280007c1a090d03c1c3d7000001a06048641e126000001a0c0003c242c600024000f0704a706570003412070003c25377001a0000f070485865700034120087838242570007c1a090003e5e127004d81a09038001e127000366a09060001e127000341200070484a607
  | 7, 1, 11 => 0x2d812000783824337000001a3a04868000f6000001a061d0241e126000347409000101e0e700024d000078482e6570003412000790c1c127000d01200078382465700034120007838253a7000010ee4048001e1260003412000783824c070000c1a090003e5e127000001a000203c2e2c600034120007838253970003480090003824fb70007c000f0704858a77000281a090783876297
  | 7, 1, 12 => 0xc1a09060001e127000001a6e048001c126000d01ada0003c1c127000001a09000384a3d6000350009000382425700034122a478001e0e7000281a0900038241c70000c1a000203c1c2c70007c1a6807838242c70003412000203c1d3c7002101a090003c1d3b700000060d0303c1c126000001409000101c6560000c263e0003c1c127002241a09150001e0e700034fa09060001e127
  | 7, 1, 13 => 0x1a3a048001e12600034120c038001e3b70003538090003c248a700026420007838246570003418680003c242c7000d01a090783824297002241a070003c242c70000c1a40340001c1270000c1a090003c1c7470007c1a6b0481c1e127000281a096d0003212700035c8090d0001e0e70000c1a3e000101e0e70000c1a00078482e2c700034260007838242c7000001409002441c126
  | 7, 1, 14 => 0x341207000484a2c7002481a09038001e127004001a09150001e0e700034000f0704858a77000341200070ec4a2c70000c1a0007839f21270000c1a450003c1c147000348a00070484a2c7000356209150001e0e700034126700038242570003412b00d0001e0e7050348009038001c128000290e0d04800321270003448090003c1c1270007c1a093403c241770027012000783824657
  | 7, 1, 15 => 0x34121a0003c2e2c700000060a0480032126000345a400483c1c127000001a09278001e12600024000f07048c06570003412dd060001e1270000006060483c1c12600034123e03800242570000c1a000783825377000741a090003c1c12700034120007838253d700034123e000387625700028800900038246570003426090003c2417700034d60900038242570007c14450483c1c127
  | 7, 2, 0 => 0x281a40048382429700034000f07048585670003642000203c1c2c70021014090003c1c12700034000f07048591e700034123e0d0001e1770003412009f83c1c1270007c12009f03c1c12700034122a0003c1c657000281a406d0001c127000342a090003c1c12701a241a450003c1c128000001a6b338001e126002241aaa0003c1c2c700024000f87838246570003562070003c242c7
  | 7, 2, 1 => 0x7c1a00070484a2c70000c1a450003c1c3b700034121a0003c1d377000352e45048001e0e70003412000203c1c567000340e000784858657000342a06048001e12700034080f07048522c7000347409340001e1270003478090003c1c12700034000f070ec58657000281a09000659e12700034de090003c1c127000348a09003f41c12700034121a0003c1cf97000001a060483c1c126
  | 7, 2, 2 => 0x35900007838242c7000d01a09340001c127000341207002441e127002ac1a090003c1c3b7000341200070484b407000348a090003c1c1470000c14da0003c1c127000348a400003c1c3b706b9012680003c1c128000001200078387a6560003412000203c2436700000060a200001c126000341200078482e5670503412670003c1c12800024000f07048cae2700036480007838242c7
  | 7, 2, 3 => 0x3412000783a86127000341342038001e12700024000f070eccab3700114000f07048cab37000240e000784858657002581a09000641e3b70000c1a3e000382425700024000f070ec58657002101a090003c8412700114000f070485865700024ce000783824657000341200a083c1c1270003474091f00024257000340c093403c1c127000281a090003824fb70000c1a00070484a2c7
  | 7, 2, 4 => 0xc1a09003f41c1270000006800003c1c12600024000f07048cb447000340c090783824487000001a0007838282c60002434000c83c1c6570000c1a45000641e12700034cc090003c1c127000247c070003c246570021c1a09150001e0e700034123e0783824487002241a1a0003c1c2c7000240e0007848cab370003412000783828337002581a9c048001e12700000063e0003c1c146
  | 7, 2, 5 => 0x7c000f070485865700034132107838246070003412000783824487000001a45201a01c1260007c1a090383c245670021c1ab104868000f70000c123e00038242570002401140c83c24657002d81a070003c242c700114126807838246570000c1aaa0003824257000340c091f03824257000341200070484aa770187d12090003c1c1280003400046703c1c2c7000001e0e090b0ca337
  | 7, 2, 6 => 0x340c0900038242570000c1a09570001e0e700034120007838254570003413140c83c2429700024000f0704a806570003412070003c24337000341200070484ab3700035dc0007838242c700000063e038001e1260003412000783876337000348a00078382433700000063e0003c1c3b600034129a0003824257000001a090003c1c3560003562090380024257000011209003381e0e6
  | 7, 2, 7 => 0x1ab5048001e0e600034014807838242c70000d56090003c1c1270003480090003824217000001ee307048586570004c12000783824657003641aaa048001e0e700034000f07048586570003450090d0001e0e700034121a0003c2e657000001a1a000641e2c6002d0000f0704858657000353809000641e3b700024000f07048cb4770000c000f070485865700024000f0751824657
  | 7, 2, 8 => 0x24000f0704858657000348a060483c1c1270002534000783824657002c412070003c2465700034541a0003c1c2c700000063a1f0001e1260000c1a090d000320f7000001a06098241c1260000d540007838246570007c1409000101c127001141200070484a65700034123e0003c1c3d70f82954090003c1c128000003ee60483c1c1260000c3e09000641e127000341200078387a2c7
  | 7, 2, 9 => 0x7c1200070484a65700024000fa5038246570003412dd0d000320f700034540007838242c700035c0060483c1c12700034000f07049f62c7002d81a000783824a7700000000e09094586560007c12000783824337000007c0007838243360000c3e400003c1c127000356800078382433700024000f07048cab370000006130003c1c126001881a000203c1c2c70003413490003c1c127
  | 7, 2, 10 => 0x4d8063e0003c1c1270003412000783824337000366a090003c1c12700000063e0003c1c12600034132e0003c1c1270000c1200070484a65700035c0090003c1c12700000069a0003c1c126000001a0e09094522c6000001a0607838242c60003412ee000382425700034120c5c8001e127000001a3a14024000f60000c1a7d0003c1c127000001a090003d321260000006061f03c1c126
  | 7, 2, 11 => 0x341200070484ad770000c7c680003c1c1270000006c80003c1c126000340c400483c1c1270021c1a090003c253770000c1a09070484a2970000c1a060483c1c1270002400e3070484a657004d81a0007838242c700035900907838242970007d68090003c1c12700034000f07048594b7000001a0007838242c60000168000783824b36002d01200070484a657000001ab1338001e126
  | 7, 2, 12 => 0x281a060483c1c12700034120c0003c24c07002ac1a0007838242c700034122a340001e177000001e0e090b14e65700024000f07048cb4d70000c1a090003c1c357000001a09150001e176005301a090003c1c127002d81a090003824257000347c00070484a2c7000341200078386a337000003e0a049a01c12600034000e0909458a7700034120c150001e0e70000c1a090003c1c127
  | 7, 2, 13 => 0x34fa0007838242c7000001a6f0003c1c126000347c00078382433700034000f070485833700034120007838254470000c7c00078382433700000120e0909452656000348a40049a01c127002d812000783824657000d01a093203c1c127000f8000f07048586570000006000783824d76000001e0e090b0cab370003554090003c1d3c700024000f07049f6657
  | 8, 0, 0 => 0x1881a090003c1c12743834120007838242c80000c1a090003c241770003426090003c1c127000355409000641e1270000c1a09000101e0e70007c1a093403c1c12700034800007838242c70187c1a090003c1c1280000c1a3e0003c1c1270003474091f0001e1270000c1a0007838242c7000001a09000101e17600034120007838253c70007c1a090003c2417706aa812000783824658
  | 8, 0, 1 => 0x183480090003c1c128558281a090003c1c12806914120007838246080000c1aaa0003c1c12700034123e0d0001e0e7000340c091f03c1c1270003412000783824a77000348a090003824257069f480090003c1c1280003480090003c2417700034121a0003c1c2c706c0554090003c1c128000281a09000641c12700034120c340001e127002241a09038001e1270f83480090003c1c128
  | 8, 0, 2 => 0x3412000783876657000001a00070484a2c60003412000ca6c1e127000341200078382456700034123e0003c1c12706824340007838246580003412000783824b371a00c1a090003c1c12800034120007838242e700034120007838242c700034129a0003c1c127002241aaa048001e0e7000356209038001e12700036420007838242c700024000407838246570000c123e0003c1c127
  | 8, 0, 3 => 0x6a7080090003c1c128000341316038001e1279b03554090003c1c1280003590090003c1c12706c04121a0003c1c12806824d00007838242c8000001a09000482e25600034121a000641e1270007c1a09000382425700034000f87838242c72887c1a090003c1c1280503412000783824218000353c090003c1c1270003412070003c246571a03480090003c1c1280003412040783824297
  | 8, 0, 4 => 0x9b2241a090003c1c1280003412004d83c1c12700000000f07048586560691412000c83c1c1280007c1a450483c1c12706aa812680003c1c128000341200023381e0e7000340e0007838242c70f8281a090003c1c1283103412000203c1c128000281a0007838242c7002241a090d0001e0e70682418070003c1c1280011412000783824657068247c680003c1c1280000c1a090003824257
  | 8, 0, 5 => 0x2d0120007838246574483412680003c1c1280f83412000c83c1c1281a0281a090003c1c128000001a090203c1c2960000c12000783824657068247c000203c1c1280183412070003c1c12806824000407838242c80003412ee0003c1c127000001a090003c1c2e6000001200078482e656002101a090003c1c12700034120007838241c70000012000203c1c6560007c12000783824657
  | 8, 0, 6 => 0x1200070484a65600034000f0704858a77001881a09000101e0e706824d0000783824658000001a3a048001e12606914123e0003c1c1280003412db0003c1c12700034122a0d0001e0e706914120007838242c80003412000783824d770003412680003c1c3b70003412008e83c1c1270003602090d0001e0e700024000f71838246570003412000783824657000001a090d000320f6
  | 8, 0, 7 => 0x348009340001c127000341200078482e2c70f834123e0003c1c1280003412000203c1c2e700000140d04800321260f834120007838242c8000001a09070484a2960f834129a0003c1c128000001a060483c1c126002d81a090003c1c127000347c0007838242c70691554090003c1c1280003412b00003c1c12700034122a0003c1c1270003412000783824fb700035c8090003c1c127
  | 8, 0, 8 => 0xfa241a090003c1c128000001a09150001e0e6002241a0007838242c70690190090003c1c1286ca241a090003c1c1280183554090003c1c128448348a090003c1c1280f83554090003c1c128000341200078382537701834123e0003c1c128004d81a090003c1c12700035540007838242c700034120007839f21270682454680003c1c12801834120007838242c800034123e0003c24177
  | 8, 0, 9 => 0x2ac1a090003c1c127000348a400003c1c1270f834120007838246580003412d30003c1c1270000c1a450003c1c127000355409000382425700034000f0704858657000348a09000641e12701a241a090003c1c12800034121a000101e0e7000001a070003c242c6000001a0007838762c600034123e000382425706914120007838246580000c1a090003c1c147000341200070484a2c7
  | 8, 0, 10 => 0x34fa090003c1c127000341200070484a657000001a0007838242c60000c3e090003c1c127000341200078382433700000063e0003c1c126002a812000783824657002d81a0007838242c75583412680003c1c128002241a090003824257000247c00078382465700024000f07048cab3700024000f070485865701834120007838246580007c1a09000641e1270003450090003c1c127
  | 8, 0, 11 => 0x6824000f07048cab3806824000f07048586580003412fc0003c1c12700000120007838246560007c14090003c1c1270183412680003c1c128069f412680003c1c12800034120007b8c1c12700025dc0007838246570003568090003c1c12700034d00007838242c79b00c1a090003c1c12806824000f0704858a780000c1a090003c1c12700224120007838246570684c123e0003c1c128
  | 8, 0, 12 => 0x18341200078382433800024d00007838246570691480090003c1c128
  | 9, 0, 0 => 0x24000f07048cac0006824000e090958060d048001e0e09387c1a090003c1c12700034000f0704858c0d22824000f07049c1a09340001e0e0938001a090003c1c12606824000f07048cae00068240e00078498000d048001e0e1db034121a0003c1c1274483412000783824e0d55024000f07049c1a091f0001e0e093834120007838242c7
  | 10, 0, 0 => 0x1a090003c1c126
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x780ffffc0e0000fff00000780000fff00078e38fffdffff00000000780fc0fffe0078000fff00000fff0000
  | 0, 1 => 0xfff00780fc0fc0ef80000000000780ffffffe0078000fff0f800000fff007ff00000000078fff0000
  | 0, 2 => 0xf87f03f03f1fffffff000f0780ffffc0e007800000000000000fff00078e38e38d0078fffe38d0000fff0000
  | 0, 3 => 0xf800fff00000780fc0fc0ef8000000000f800fff000f0000fff00000078fffe38d0780fc0fffef800fffffff
  | 0, 4 => 0x78000000000078fffe38dfffffff000f0000fff000007ff0000000ffff000ffff07fffff000f0000000fff0
  | 0, 5 => 0xfff0ff871c700020000fff0000f800fffffff07ff00000000078ffffffdffff000ffff0078e38e38d
  | 0, 6 => 0x780000000f87f00003f10078fffffffffff000fff00000fffffffffff00000000078fffe38d0780fc0fffe
  | 0, 7 => 0xfff000000000000ff870001c7200000000000ff871c71c720780fc0fc0e0780ffffc0e0078e38e38d
  | 0, 8 => 0xfffffff0000000fff007fffff00000000fff00000780fffffff07800000000f8780001c7207ff000fff0
  | 0, 9 => 0xf87ffff0001f87f000fff10078e38fffd078000000000780fc0fffe0780ffffffe07ff0000000ffff000ffff
  | 0, 10 => 0x7871c7000207ff000fffff800fffffff0780fff00000780fc0000e00780000000ff80ffffc0e07ff0000000
  | 0, 11 => 0xfff00078e38fffd0078fff00000780000fff0ffff000ffff0780fffffff0000000fff00078000fff0
  | 0, 12 => 0x780000000007ff000000007fffffffff00000000000ff870000002f878e38fffd0780fc0fffef800000ffff
  | 0, 13 => 0x7ff00000000000000fff000780000000ff80000000007ffffffc0efffffff000f000000000000000ffffff0
  | 0, 14 => 0xfffffff000f0000fff0000ffff000ffffff87000000000000000000fffffff000ff87f00003f107fffffffff
  | 0, 15 => 0xfff00787fc0fc0e07ffffffff00780000fff00000000fff00000e38e00c0780ffffc0e0000fff0000
  | 1, 0 => 0xff80fc0fc0e0780fc0ffff0780fc0fc0efffffff00000780fc0fc0e0078e38fffd0000000000000000000000
  | 1, 1 => 0x780000000f8000001c72f87f00000000000ffffff00000fc0e38cf87f03f0001f878e38e38df800000fff0
  | 1, 2 => 0x78e38e38dff80fc0fffe0000fc0fffc0780fc0fc0e0780fc0fc0efffffc0fc0e000000000000780fc0fc0e
  | 1, 3 => 0xe00e38c07ffe38fffd0078fffffff07fffc0fffe07800000000000000000000787fc7fc7e0078e38e38d
  | 1, 4 => 0xf80000000000780fffff8f0078ffffffdff870001c72fffffff000f0078000000007fffffffff0078e38fffd
  | 1, 5 => 0xe38e00c007800000000078e38e38d0780fc0fc0ef800ffffff007ffe38e38d0000000000000780000000
  | 1, 6 => 0xf800ffffffff800fffffff0078e38e38d07fffffffff07ff00000000078e38fffd07fffc0fc0e07800000000
  | 1, 7 => 0x7ff0000000ff87000fff2078000000000078ffffffdf800fff000f0000000000000000000000fffffff0000
  | 1, 8 => 0xf87800000000000e00e38cffff000ffff0078e38e38d0000e38e38d0000fff00000780fc0fc0ef87f0000001
  | 1, 9 => 0xfff0000000000000000fc0fc0cff87000fff0f800000fff0f87800000000000000000000000000000
  | 1, 10 => 0xfffffffffffff870001c70f800000fff00078000000000000000000f87f03f03f10078e38000d0787000fff0
  | 1, 11 => 0xff871c71c720078e38e38d07f8fffffff0000fc0e38c0000000000000000000000f878fffe38d0780fc0fffe
  | 1, 12 => 0x780fff0000000000000000000fff00000000000000007fffffffff0780fc0fffe0000e00fc0c0000ffffff0
  | 1, 13 => 0x7ff000fff007fffffffff000000000000780ffffc0e007fe3fe38d007800000000078fffe38dfffffff000f
  | 1, 14 => 0x78e38fffd07ffffffffd00780000000f87803803f10787fff00000780fff0000ff80fffffff0000ffffc0e
  | 1, 15 => 0xf800fffffff007800000000000000000000000000000ffff000000f0078000e380f878fffffff0000fffe38d
  | 2, 0 => 0x78ffffff007870001c720078e38e38d0000fff000fff8700000000078fffe38d07fffffe38df878ffffffd
  | 2, 1 => 0xff80fffffff0000ffffff00078e3fe3fd0078ffffffd0000fc0e00c007fe3fe3fd0078e38e38d0000e38fffd
  | 2, 2 => 0xfff8fffff8f07f8fffff8f0000e38fffd07f8ff8ffff007f00000000780000000007fffc0ffffff80ffffffe
  | 2, 3 => 0xf878ffffffff800fff0000f800fffffff0000fc0e00c07fffffffff078000000000078e38e38d007f03f03f1
  | 2, 4 => 0x7fffff000f0000fc0fffe007f00003f1f800fff00000000000fffff8000000000f800ffffffffffffffe38d
  | 2, 5 => 0x780fc0000007fffff000000000000000f8001c700020078000fff0f80000000000780fc0fc0eff80fc0fc0e
  | 2, 6 => 0xf80003f03f1ffffe38e38d07ffffffffe0078e38e38d07ffff8ffff07871c70002ffffffffff00000ffffff0
  | 2, 7 => 0xf800000ffff07ffffffffff80000003f107871c71c720078e38000007ff000000f000003f03f107ff0000000
  | 2, 8 => 0x7ffe38e38d07ffe38e38df800000000f07ff000fff0f878e38ffff07fffffffff0000ffffffff8001c71c72
  | 2, 9 => 0xffffff0f800000fffff800fc0fc0e07ff000000007fffff000ff8000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x57aaffffc9ec666fff24903799fc9fffe29f9e79fffdffffdb6db6fb7ddfc9fffeadfde79fffd4222fff2490
  | 0, 1 => 0x2111249fff01788fc0fc0efc44924924b77bbffffffe29f9e79fffdfd55b6dfffb87ff49249246bfbffffffd
  | 0, 2 => 0xe87703f03f15aaadb6000fd7eeffffc9e08f8c30c30da555249fff008f8e38e38ddefeffff79fd666fffb49a
  | 0, 3 => 0xfe66fffb6db97eefd2fc0eff77db6db6b5800924000b7622fffb6da4afafffe79d3799fc9fffe1800249249b
  | 0, 4 => 0x3799d80db6ecefefffe79ddeeedb6000fc777fff6db0afffcb2db6d1999000492f02aa4920004b555b49fffa
  | 0, 5 => 0x6951b6dfff9d6061860002e666fffb6d07800b6db6dbefffdb6db6d6bfbffffffdbddd000db6f8cfce38e38d
  | 0, 6 => 0x29f9c30db6da855000036108f8e79e79dfffffffffff000024924907bbbdb6db6feefeffff7dd7fd9fedffff
  | 0, 7 => 0x7511b6dfffa84440000000b5050001862a6666dbb6d0f7071c71c7297ccfc0fc0ef7eeffffedeadfde38fbed
  | 0, 8 => 0x84442492490a7776dbfff0c7fffff6db46a62fffb6d91788fc9fc9e1788d80d80e32fa4925146a7ff6dbfff4
  | 0, 9 => 0xca66fff2491a955249fff1adfde79fffd57aadb6d80e7799fedfffef7ffffffffef7ffdb6db6e3999000db6f
  | 0, 10 => 0x2a428a2924901990004924480026d249177bbffffffe1288d80000e6bfbdb6db6dffeeffffedfd7ffdb6d92e
  | 0, 11 => 0xed55b6dfff9afffefbfffd4afafffe79db7ddfc9fffe89dd000492597ccfc9fc9ee555b6dfff06bfbffffffd
  | 0, 12 => 0x7aa4924804b7ffd92db6e03bb6db6db44222fff249094040000002fdfdf7dffffb7fffdbfffe3800000924b
  | 0, 13 => 0xe7ffdb6db64ad55a69fff9adfdc30db6dffeedb6da4fd7ffffffdbe5888924000fc555b6d6db06333ffffff0
  | 0, 14 => 0x1aaa492000fee66fffb6d93888000924ff7071861862a555249fff04aaa4b600052811000036100882492494
  | 0, 15 => 0x2951a69fff9978dfc0fc2ee7ffffffff427bb6dbfff42111249fff008e8e38e28d7feaffffedfe777ffffff0
  | 1, 0 => 0xffccfe4fe4f1788fc0fc0e3fc8fe0fe4ffffffffffff5fc8fe4fe0f69f9f7dfffd5400924900a8c448208209
  | 1, 1 => 0x2fa492410430000001042e8770360361f777ffffffa3698fc9f7dec8660360001fcfcf3cf3cf7911b6dfffb
  | 1, 2 => 0xccfcf3ce38dffddfedffff6bd9fedfffd9fccfe0fe0f17bbfd2fd2effffff6ff6f3400900924abfccfe0fe4f
  | 1, 3 => 0x8d8e28e38dafffefbfffd4afafffe79db7fffdbfffe0799480492486664920000178bfc3fc3e8dfde38ebad
  | 1, 4 => 0x7800924924b5f88fedfe9fefffffffffd310100018628aee492000501f941049242bfbefbfffd01b96596db4
  | 1, 5 => 0x54a8f3cf08e4afadb6c30daefeefbf7dd7fc8fe4fe4fff77ffffffb8fffebaebad6840924924985fd4104924
  | 1, 6 => 0x280024926d1fc44b6db6db9cfcf38f38f87ff6db6db403bb49249247df9f7dffff97fffd2fd2e87cc4804804
  | 1, 7 => 0xcfffdb6cb2db515249fff287ff492492468f8f7df7dd5a22fff249bc666db600007400924924adeeedb6000f
  | 1, 8 => 0xfefedb6d34f3498f08f3ce319900059668efeebae38d08a8e38e28d5622fffb49ab7ccfc0fe4e88440000001
  | 1, 9 => 0x3511b49fffa284082092491788fc0fc0ef7173cffff2e95526dfff1fdfdd34db6fac448209249a4440009240
  | 1, 10 => 0x7bbbffffffff7071c71c72f51534dfff287ff492492403334924920683303f03f108a8c30000da7172cbfff0
  | 1, 11 => 0x73031c71c7268f8f3cf3cd7ffbfffffff0298fc9e79c4840924820985550004920fefeffff7dff7ddfedfffe
  | 1, 12 => 0xc7eefff6c94c4449240000ce66fffa6999444900900a17bbfdbfdbe03996c96db429c8e60fe4de777ffffff0
  | 1, 13 => 0xafffefbfffd43bbfff6db4b444900924adfeeffffe9f08fae3ae38d86fe49241047efaffff7df96ae4920006
  | 1, 14 => 0xedfdf7dfffdefffffffffd03fb4924924e87503d03f1c727fff2cb047bbfff6db47faaffffedf5000b6db49a
  | 1, 15 => 0x7840b6db6db84fc41041042111249fff0600092492409ccc000000f08f8e38e38d78f8f7df7df4800b6da699
  | 2, 0 => 0x6bfbffffffd0101000082008b8e38e38d4222fff2490d60618600025efaffff79fcffffffefbdfffffffffff
  | 2, 1 => 0x7f88fedfedfef77ffffff908f8e39e39d0bfbefbefbd4ac8fe4e60d08fbe3be3bd3cf8f38f3cf2988e69fedd
  | 2, 2 => 0xfffefffffdf5ffafffff9f2800a69b6d93ff9ff9ffff8055000012007bb49249241799fc0fd2efffffffffff
  | 2, 3 => 0x7afaffff7df7800b6db6db7911b6dfffb1688fc0f40e0bfbefbefbd87dd48049245cf8f3cf38f003301b01b0
  | 2, 4 => 0x87ff49249243000b49b6da001100001207a22fffb6db000000000007c00924924b7a22fffb6dbfffffffffff
  | 2, 5 => 0x1788fc0fc0e43bbfff6db4d444924900a50001040002a5fd659fff4a84400002417788fe4fe4e7f88fe4fe4f
  | 2, 6 => 0x680002d02d1fffffbefbeff7ffffffffe0bfbebaebadbfffffbffff02020820000fffffffffff6000b6db6d0
  | 2, 7 => 0x3911249fffb23bb6dbfff42800000024103030c30c3008f8e38e38d008800000040000009009003fb4924924
  | 2, 8 => 0x3bb69a69a40bfbebaebad1800000000b03bb6db6db438f8e38f3cf57bbffffdbe2111249fff070001451452
  | 2, 9 => 0x3336db6db0fc44924924b7800b64b64b03bb492492442aafff24947800924924b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 334 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 334 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 334 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 334 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 149
  | 6 => 1043
  | 7 => 1708
  | 8 => 347
  | 9 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9e46a9a624228c9212567cfc11f8e7000237131f
  | 5, 0 => 0x261ecce9254e007f250f6e2224f6d55224a3a7cc2370eef8228e9ab62203747221f9e79b21f5bb8221f08b37215ac63221188c4b20d92e911eb57dcd1e651b9a1e09a5fb1dcdd2eb1c232ad61bee26781bbce3351afa21601931a3ed18e8b3ea180892591781dcfc16524e6b15bd87b31431679911808c63114c0e9d110124e50ff935a80d1942b50d0c4c830cf727850cd724870c64472b0b34eb030908e4760900df4d08b4332f08a35d940890788a08519aa808056d6a07a070a5079fe6880766c93206b1fa3b05fa5d5b05cfdb880512f9cd03bea01003986d1102b175ca02a1e0e901cf062c01ab8b77019edeca00f1d0b900b4864e00aef90d009407a4
  | 5, 1 => 0x772640de767eecd2735aa4916ea454886cef4e0f6a98333268b3a7a167b0df5a62ab983f5f88d84e5f07cfbd5d7092ff5d165d755c6d1bf35b8988275a911bac58ac77a95763932a556cd3b953ef70ce503251584d12bcba4ae07cb04a7584eb492398ad47d9a55a47c33efa473a79b8472c7a084615c8604544149042c008714264e1e84257907a3e6b7c003d8c4b033c9fa1613c3f75733c37704a3be9384e3b3bfe6737ebd64a36b44af8368446403547730834eeb6113443fbfc33f283bd33acb4b132dec133318cf156317ecfd02e719e272de5fd262d7c1d8b2d6e271b2d1f84cd2d0d56ba2cdd2f582cc1104d2cba186a2bed499b28a936df2867ec97
  | 5, 2 => 0xe4bc5046d6880005d3ed4a53d38df7ebd3427f12d1067e26bf64322ebf52c642b0ea1728a6741c27a1d048f3a1c179b5a11ab5b69f3f599e932ed53892e7dfc78da6015989fb481f8657f1847a0077ad78704068
  | 6, 0 => 0x4171e1304167c59040225c903e97c2003b01840039208d6038ac30f037aeb6803691d8903207bf2031706ff03093f3002ffd07002f7271b02f52e5802ed76e002c2733002bb11ce02b06b5e02af974302a101ba029c700d0297e16d02927b050278cb170274425f026edd36026c30db024504c2022dc36b0220f75e021ed27d021d9b2b020d69e1020b84500206798801ed2ce501d574db01cc94df01ba6766019d43d001925d2d017f9574017bc28801712da20164ad4a0161ef600157935c014ff8f2014667f301138e6b00f1a92900eda6d000cc359400c91dd300bf18a7009d3f6b0093f2240093779600476be2003609f0002644d40024af720017df00
  | 6, 1 => 0x929451a0924b4f908f40b1b08f12b6408ce644708a115d808816f3c087eefb0087ab52b0871934608713ef3086de6eb0867404c083d8dbe0807682c0804782a07fdaf1307fd772d07e3eaf207c66ad007bb514807a8e414078aa6e807821ac70779e428076a81db075f48af07522af607417181072dfd6106da5d1906a4af2706a2d7160699ad8c067123780661e8aa065e1a0b063eb569060b6b2305fc91eb05f74ccd05eabb9705d170a005c96b7705bfac7105a9cb9c058919bd0559f6f20558271f054dcc23052ff4e704ea9f6504cdf99404ab0cbb04a675f9049d52630496165b0484aa6f0482ae20047e23ac046d3a5f045520530434fb0b0434619d
  | 6, 2 => 0xede8de40ea578f40e9f09750e6c5d550e445e6f0e33c7b90e3238da0e2c33560de61e570dd0df7c0dcf85ae0dcc0bcf0dbdb3050d8e464c0d7ee77d0d7d39c90d70a1550d587b960d497dc50d2ee0a20d2510460d0994b80ce525af0ce2d5bf0cdf040e0ccdada20c6777fe0c4cb7f20c3350430c16fa7d0c0b05f50c0249c10bfaf1b30be98ba70bdd9cb90bcadab60b9c4c600b78f2cf0b68c7490b54c5740b4757a70b07704c0abc77530ab80c670aac88270a8a73a20a82b9610a67cf9d0a4764270a4245590a247bf20a168ec509fa4f0909f1447809e7f24b09d07f5009a625e4097f4255097592310960ce1e0959b9c70954fe24094064830936b680
  | 6, 3 => 0x1609a14c1603466915aa1fac158f211e156c4b45156000a1155c002a152894da14f1126714df982714d2f7b214b2448214a977a01485e532147277dd146f29101446285d14236cd114166b2a1407801813e31af813ace8e21396586d138a32f6138464a0135a6c1f13184b0412e4bc4812e36a6512b5948112b4318812a9a75e1285d6bb1263f20b12628def120ba63111bf061e11bd647811b7e15f11ac3f7d11768848116a6439113b8c65113a92531125a730111a163610deba9210dcea4f10cc74e510c60eba10a3b788109cdc0a10716b7f1039fa5f1030ac591020d7ae0ff3aced0fb743790f9f64830f9a1f1c0f8e2b7c0f34ce930f24bd2c0eed8d36
  | 6, 4 => 0x1c84433a1c79f5e81c660f9a1c5d1ec61c5c0c7f1c1c38e51c1798851bc7e50a1bb9f6c01bb69d261ba8bbfe1b933c3b1b8df3851b89dfd71b3867eb1afd64681ae554351ad66c721aace10f1a931d4b1a5972101a4034e51a24a5611a1faa901a19a3f019e258ae19cf0e581996d3a0197686c8195a53cc192ae4a31901ff7618eb654d18e3578118d6b6df18933912188b5b2c187bdea4184fa470181fc8e31819586617fcab6d17ed9d6317d0b54517b5b07c1791c31b1783d36c177c24c6174fa9fc174a66f41723f9b616dee14316cc4b1e16c0d6f216bb4fdc16a4b7e71674e6f0167270b2165ece16165d2f9b164cdf49163ee168161f2f3e161eb020
  | 6, 5 => 0x21cc293821bcb22321b06a80219bbe5021962dd5218b9ee8217b5016216f42df216433a521615074215f5a4e21377717211a9ea9210efa1120f1dbdc20d921aa20d81f9920b0da2a205e640f2045820a201ae0ab2014f6ab1fedfe401fde28751fdb11621fd6fde91fbdd8d01f92e1ca1f3c13b81f3685331f17b8491ef1f7d31eeeab721eed5f181ee7493a1ebc6b161eacad181ea65d111e8c3b201e84d39d1e7ddf8b1e5ef3fa1e1c47041e06cafd1de0f5af1dccc0fc1dac9b8d1da7567d1da2a57e1d805d001d7b9bcb1d73bbff1d5b97f41d59d9901d4a39ee1d030f481cfc2d911ced2c9a1cde10241cd8c0c51cce4aea1cb5070a1c9877651c8d56e3
  | 6, 6 => 0x2884ead12884dff528605ff2285cb79e282d00c6282b5bee282a191f28208c8a281d266a280d6039280866d62801900927cfa11327c19bb627af7a3c279d39bc279b3026277e5b222763b4452758d89b2757262b26fd17c326eabb2426c1dd70264c30bb25eeae9125b99fca25b515bc257effb42575e075255bbe50254f63322544fb4a253dfebe2529416124ffc07724f266bc24a4250f248fac642475901f246bb9af2451186b244e1776244c2bbe242241792402d8e523cd54fa23c4512323bdedc823ba445c23927c2c232f66fe22e4e37422cba4cb22c3483722abcb44227c8dde2272e8242220fa762213efbf220c1d132207cc62220733a021f40ce0
  | 6, 7 => 0x3248f8a03233d5c132124cbd31e129cf31c9e7fb31be485b31b943cb318db08c3172c346316f6ac931553d0830f7acad30dbd1c330a847893080f7a2307fd5a43026e69c3005149d2ff6b33a2fa116792f27ccae2f1271432ee988632edc67e82eb1aa0b2e6739dd2e4fb54f2e24c0572daaeabe2d8a3db72d8527902d6e9c8c2d42f9ae2d0ad4eb2d0aae6a2cba7b832cabab1c2ca7cc942c9cfbe12c076e612bf12ccd2bb32bc42b444d022b162e922b02aa232ad8b4fe2ab8e1002a540cb72a2ee2d82a2bc0b029cc241b29c07ba329b78ded29635a19294d9b1829475b4129466cc8294649b2291e233d291cdbfb28edfff128da21d628a9b2a3288aeb7b
  | 6, 8 => 0x38f6b3ae38ec4e9938d454a138a57e7238996d933894a9c43871fe9c38682f7c3863f5b33859bf82384a469a3844f333382e8b05382bf0e737faf28037d86c2237d4b60c37c23aba37b29b0037b03d8737aeca81379a7acf3762879937495683374712233721e5e336ee760c36ecc90d36a6dd223682093a3653a314362366d0362296fc360b23cc35ca1dc935b0074a35543733351634a535107dd334d8372634d4440f34bd92e334b9a36934ab5128349d907634567be83416d4c8340cb4d533f8911933d5352133979bf3339493493390e857338dc01b336f124e335391b93348b4f3334630f9331fcdc433062eb73302fa8b32de3716329081f83258c5ce
  | 6, 9 => 0x417a81cf40fa384240f4de0640ef0ccc40bd2085409e512f409bedcf408b1a0f404153d23f8599403f6a061b3f4744ac3f27a1e03ea19f2f3e7d490c3e7c507d3df477883db3c9343d9545a13d92830a3d6bc43a3d6089e83d4ea0913d38a13c3d33f2403d33b6af3d3176853d1d8ff43d09dcba3d08f82f3ced50903cd8d6743ca94b9d3c6f06393c5ad3bd3c169cb33c0a0b453bfd06563bd5fbc93bcc4b8e3bc21c1a3b8623143b73fcfe3b4281463afb57d93af245df3ad170e73a9db79d3a97d29a3a8577a43a5d66603a2f9af33a2a1bd73a1b37d039ff0aaf39e4ae6339b487b639a7776639a4a11a395eae05391caa703910802b3908a1c238fab25f
  | 6, 10 => 0x4c52462c4c3d162c4bf078294bea62a54bb4aa0c4ba8886a4ba3b4bd4b6ba1de4b65ef3a4b5371224b089dd34ae9b8ad4ad1ac614a8f3f6649ac5aa849a48e5f4988d31c497e0663497a13f0496db91148ca513e4897fa7b4886dea648572086483f788b4802432547e7e09147b74cd347b02abb4781f5234717834046fb33c346f8474e46cf7d0846c41a94463f4e3a463a7636461746d645f7fc1c45f4b95e45c9a08d45b290b4451a7cea44df953344cc218d44cbe2bf448e6b27447cdcc1447c581544297ec2441cc66b43e7936943d494d443aebfc6438fcc9b438d0d484275c65e426028c642446b58423abcd3421eea3d41db53a4419bb0bf41826078
  | 6, 11 => 0x5a7cd5d25a5b9fea5a425ac05a1ab876599e2c43591383bc5904cc1958bcfd2358b2cdaf579eb597573fcff95738c896568ac96b56690c84564852af55f771d155acfc7d5597600d5544d5c35536b67c552b19d554bd4cef54552b86544c8fde54248837540d337b53c705695390477c5306af2e52c1420a5271ac41524b26e251afdf3c516f019a514f9f9550e2b3d950d199bf50974e524fb3e0ad4fa6b3264f97c1a24f6e6f6b4f6ca5d74f6898d04f5b1dab4f4be36e4ee2ed5e4eb663804e828a544e709a064e4498bf4e2ce85d4de489564dde35b34dd85f284d837ed54d05fd724d045d974cefc53c4cbc9d3b4c9daadc4c9ca0254c8407a24c7fdca9
  | 6, 12 => 0x6acee7486a5ee37e69f194fb69904ec96922a53b689ffc9e68791b126824229767c8ca4667bb5db4678acce3677ea6c866bf8142665c0eb166152bca6606f81565bb02d3651fe18465026a2964818a9364576923641d25ff63ec0c7563c6577f63addcde63914a25631ceb38630cbab362f6fbc362d8cb5d629eb84c628562b16262987a620d3d45620a6b4d61da81d361d83bd66174f9106163b4a361335c80610d46e16108626f60c89a7360c081b760a1bfe5607cfb7060745e90605485335fb0febf5f907b815f824c8a5f20dabb5f1271f25ef83f6a5dae5f5a5d78b3585d1207dd5cc97db65c368a595bd20cc75bc465f75b3f5d3b5ad5be145ac5f451
  | 6, 13 => 0x7f7543ab7f6434077ee55f0d7e84ba497e43e7e77dcaccc77dc97b187d3075cb7d120f177d081a0f7c398a1b7be36d2d7bdd1a4f7bbae2037b414a387b3832d67b0b9b2e7ac5131c7a388db179ed964e79ebf791799b9e27795568dd78a919d57879bd8477e204ed77d6b39d77b7dfa1778e48b476f1123b76d70ce87692efcb760633f375d78455755c77a174823eaa73fa226173706ce472eb043272b23bf772afe014728b0c5d723ff342723b5f1171faf6d870d873087057ab8a7020915d701d61636ff228d76f50bb2e6eb3994b6e37e5206debd47b6d96c7aa6d76f23f6d31f2c96cebd2bd6ceb68816cbac0b96bf5d6146be3bdbb6bc9dc136b417a76
  | 6, 14 => 0x9e37f7f19de3facf9cc98dc59cc04a059bfb385d9be16f2d9a73575a9921d6d497f31ca9979e785397135db295d3b89594f73396949031fb9350f6789251fc32923b94a091f591fd919eae5790fa59e5907b6e318fb5df208f3eb8b18e51e8fd8e1c90338d2a1b628d238c5c8c95ff338c4b0f768bbc844d8ba4c93a8a33cfe089df468c89cc0be389765a2b891c696588dde4a188a097518854ae03875d8dfa8755af51860042dd85d3b80c856afc7d84fccbd1844379378440133783a6829c837d4c4b83659068833bb76a82cfbae6829ec214819b4b08817779cb814ea800813dc11e80ff01e880619e928051fc708000379c7fd2e1257f9f75d57f934181
  | 6, 15 => 0xda7d736fd9a47bd8d94b064dd7a65a41d474071bd2e30369d11496afcf5a7539cf54d149ce2e0008c81b0114c7807e31c435ed36c35da802c2e7a56ac2299be3c203810ac173979cbcd131e9bccc3fbdbc9fcb20b9ef37f4b9cee9f8b8852f28b848deaeb810369fb7962072b66d692fb5b9addbb4e06cf5b42f4a0bb3458114b22deda0b20f11f1b1c88f45b17309cdb0e682dbb089e4e5b03b1c5faf81c9c5acd99b96ac38449dabbed6b9ab95de6daa79f4fcaa2e95c8a99d6bb8a98398f3a6ff52c9a6cd14ffa5a2df4ca5564fb6a475e62ba46b4488a3a44a91a39dd200a31b678da1c6ac1da0c5860c9fc1c5e79f8ea6bd9f729f979f67cab99e6ced1b
  | 6, 16 => 0xff240698fb10cafdf8bd122af3ff75e0ee984dc1ee12c54dec837948ec5739eae8f5b921e8063eb6e61459bce458c67ce3a3ad59deea4cc4de825635de5dfc2edddef438dd2b3eeedbe4c0c9
  | 7, 0 => 0x3afd08103a7026c039d2c080371f1e10342ee7a0335143e0331cac6031870e0030e9c2002fb54a102f038a702e65fec02e42d5302dd52e502db817802d338cd02b9842102afeddd02a86648028e4848028c367e02889b7e0269625d0262260a025d3a570251870002463e470229321f021a30de020b38b501e36a0e01dfe0b301be086c01b60d1501b3c5c5019f51af018fbfd2017f0d9c017961310174a011014b1908014398da0124290701189fc60118105d010c7f3d010439660103fa1500fe21ef00f26ece00eb434700c5aea200be1df10097d0320095b9cd006e76c6006c8150005018a90031cff300252651001c45a1001528ba0010041b000832f9
  | 7, 1 => 0x74e33b20735b008072330e4071ebcc60701029106e09bbe06d33f7406d133fa06ca9c6906a947f1069bd7e70674bcee0672c3e806623baf063f51ca063e63f90620bd3c0613f48205f7aa9205dba0bf05db450a05ca5a1905b8ad5a05a897e005a02dba0573298d056af0ba0567fa510560aa720544cdf605406a460533fba60532d23705079cff05050e0104fbc89704e59cd904d7a42704d064d104caeba704c05c3504b07f4f04ab1eb904a641cb047e8d150476d089046f3483046cf47e043d33b9043a6e8404327979042e843a042e037c041e351d041be4ce04142472040897420405c0820404861503f28e3f03ef618d03e0152903dc30aa03d42f3f
  | 7, 2 => 0xae4e73e0ad79ab60ad3b3c10accf95f0a9cd3050a96e8980a80aa8c0a75aa570a61674a0a5db90d0a5222730a4a18090a3a77c00a37a9f30a36dea50a2632930a128a000a0f27a80a0eeb570a01adfb09e171be09d69a7109d41c9d09c8d28f09b4023509a2b5fc098a34cd097e4be1095a8d79095537f9094cec42094a91aa09415386093db6800931d2630928a4bc091660de08f0fa870895d51908915f04088ec9d5087d4564086df8bb0867d6f50858d1ca08485be908359101081475360812e9d207f9458e07f8a01807ea863607dca06007cb813407c6446507a1618d07a09209078c51520788554107852a5a07850d32077833fa0776ae1a07540f08
  | 7, 3 => 0xde050250dde4b6f0dbb79ef0db3a33c0d82c0a60d8147990d7b98300d6a41550d42f2870d3c03aa0d37803a0d359d660d21590a0d1c37d30d17b4460d16ec7b0d152e4a0cdf0e9d0cd494d50cd3e9650cc371de0c95bf850c8fcf4b0c8632b40c7d955a0c7515ce0c5be1980c1de1fe0c1b94cd0c11c00d0c07f2b40bfab2b30bf1fbec0be15d200bd00f4f0bbf37fa0bb4cbc10bb355150baeb4de0bab8a350ba8a9e60ba04a110b9ee2060b7a8be00b78bd8d0b78564b0b70e1e80b7063db0b6ed0d30b66943c0b6549f70b5d6d290b56d81a0b529b430b4132240b236e970b2284d00b1c6bf00b0e58a10b0d46330b0603e90af1588d0aea59960ae68dfb
  | 7, 4 => 0x10c9a57610c7913810bfb41810bac97610ae3699109959ad108dfb00108d2ef010739a89106c5f9a10694624106615e5106203981058c1c110577b7e1056c74b1053e42410391595102d5d29101cf310101b3e7b0ffcebd70fe10b760fd8b3870fd149670fcf05c80fcc143d0fc530440fb9c5eb0fb8f4c10fb89c5c0fb668330fb172a50fa21c940f9f8c4e0f77eb7a0f52f7e70f4df9e70f4650ca0f250b2c0ef2837c0eef519d0ee2931f0ed51c0e0ed4fd100eabbbcd0ea36c260ea161b30e9a082d0e7e84800e7d04180e7b5b730e6c5d550e68f5ce0e68bc0a0e61175a0e5a0b6a0e52e6a00e4ee5f00e4468b30e41de8b0e2c33560dfa82c30df1acdb
  | 7, 5 => 0x14d1b9a314c1c47914b3ce6e14afea8514916fcd148f3e3a147be17a147387c8146907d9145613db140ddc3213fda56313f695b113f1bd2713e9376613d3a4da13d0d22a13ad7a4213ac2e7a139b5a021370e806135a76ff1345c7c51332ca0113315a4f131d3b54130e3cd912ffc0f812f5bc5712ee61b212e4a74a12cd736512b621211293c474128fa5881288b04612863df512805c6a12483542123727b51231c29f122fef111221f70f121e9cbe1218d9d31200824011eba8b811cb084411c9fc5911a63a9011932b79115a3e571158bc8d115340f211500d46114bc14c1149f222113fcc38113c8c99112ec5f5112b6c901100bba210e2c1d610dc4881
  | 7, 6 => 0x191c880718f4e10a18c03d9018ac6e251892709818917f94188c8d0c186d307c186b8f5c18601674185ae160184d71d41843e0dd182077a4181dbe2817f4d7db17e67a9117e2109e17e17fa417e0543f17bee38a17bc20f017a485a017919cb6178ff2431769b970176707ad1747ce40173ef4c4173b2b29172c0c58171bcf5d16d1054216c4ecbb16bf5ec016b0e23816b0be74169c2c4b168319a4167ebc1d1656f99b1653bd881635ced6161b6076161ad83315d9e63015ae5cd715930133158c99481585bdc9158342ca157fbb2e156abd5e15653d681562db6a155737d015554fd0154ef37815303b88152b3c711507038514f979f214de37be14d321e8
  | 7, 7 => 0x1d55a8d21d356b911d3526381d1a31a91d0f04c81d0c61251d030f481cf2098d1ce984f91cbc6c011cb356241ca711891ca1fc5c1c9e7def1c9476741c6ef0421c60da2c1c54452b1c1695531c02e4e51bf541bb1bf4b44a1beeb5211bec3f701be722ec1b9b06e31b97141f1b92525e1b8240731b2578211b0cee2b1b070ec61af0de741aeeab4a1ae554351ac426e21ac1b56d1a9c1ed41a939d131a812e9f1a6888a61a55d2fe1a28899f1a2448241a19db761a190bd81a09085a1a0397ba19fe5c5019f1854419ed676819d99b6119d6e67819d3606619cf2ef519bfab7f19b78031198257a3195e483819570811194d4526193eb12919324a891929eff6
  | 7, 8 => 0x21c06e8b218bfd29218826ed21677a512161cccc215072a82125b16720fdc49f20fb4f1320e5768320d3d93220d26cd220b14afe209745b2208cb3242076b11e206d00e32054612c2051b98a204cfb9c202b42ec202b40b22014b3ac1ff8840e1fd3cfbc1fcf63731fcef5c61fce16b31facd7a31fa9b9161fa298c71f9d5e2c1f90ec081f7437a51f72fc451f402f911f21ddca1f21d40d1f181ed11edef9701ec8b1a91ebc9cbe1eb906901e9a33da1e84d39d1e835d671e82e74f1e6e6ef41e6d8bf11e67d1a11e1b2e8b1e0c97d61de210981de04d2a1ddddd6f1dd645d51dca328c1dc7c5df1dbf2e791daf8ff81dac9b8d1da1c6791d7dcfe71d618f34
  | 7, 9 => 0x2613f6fd260ff3232608ac44260856bf25e2d44e25d1910e25c5d19325b9cf3c25a09b1c25a0292e2597e269258171fe257d279f25720095256ad9fc256a98792563fe19254ab6f825492096254384522538f02525029ba324f858f224e19c2324cde72424cbfbe924c4815c24b543d624a4de9024747244245dbecd242a74e023e95a4623e1233a23b46a6b23a860372392e36b237b121b2371f15e2363757d235dd3e723450ca42343ced9233bab0922f2103122eebb1f22b45cbd22b12ef022b0f35f22a78fbf22a39c5a2287196a228611c722739374226708832261afbb225227cd223fc74c223ec96b222383cc2222da93220099e721da66e821d532ca
  | 7, 10 => 0x2aff1c0f2afbe5a92ae3339f2aca669f2ac5b9242aa75ad22a9ce4ac2a9c4a942a8854e22a7f6c962a71ab6e2a5a95a02a2da5722a20277c29fa197129ebfa5729ebd86a29b7a5ed298af18b296c9814293af78029357dda292d555f2920d6ee28e07b2128c7a7d928a5bcb4289b7f932898a3ce2896df982890b9ae2885da4d285be9dd285a7d782841347c28346bd9282a54532825298d280d603927e4956727da4ea927d962b127bf8f0327bc39d027b43dd427b02c0a277d40ea2771952f273a51312737a5c42730f4cd27298cb72726dd472712fa9f26ebfa1426ea4fbb26df5c3926de0b2926c74c0626c65b7f26b6092926716826265cadf826144d36
  | 7, 11 => 0x307048ba306461c73056984b30563133304644a53034e8e03032c0d8302f8f99302c87ea302a880b302a0ae3301c9a442ff3d82e2ff107542fd90f922fd47d2f2fca040d2fb48bb32fb224de2faa7f832fa726f72f9ebac62f93c7542f5034ff2f41cfb22f3d7c162f33f4072f2c01812f244e602ebb4bb12eb1aa0b2e82a4b62e80ed852e6891712e46958b2e1d68462e11824d2dd5e4112dc1e02d2d8b0efa2d1928f62cfd4cb22cf45da32cd1c4992cc6b4a22caf1be12ca409f32c9d909e2c9c3fd02c98e8d32c7c11932c60eef42c56f4bc2c53bad92c2419fa2c13df762c076e612c0296712bf8c3742bcda1632bcb8a6b2b411ce62b351a482b2a190d
  | 7, 12 => 0x35a75d5235a3a0cb359155a7358f846f3576bc213564cd08353f3678353b912135389f973537a444351d76cd35043b223502d30835017f8434ee4cf734ea9d8534d0c55034c730bd34c3851934986d8f348ee9a3347b000a345c48993434cfff3402387733f67b8d33cc835133c4485d33c0d8fd33bdd48c33b8069c338c9ad2335b2d8833513a603344a17a3342c8b8332ee49d33102a5c32d4864e32c206873289020c3270438c324e9ca53249d88e322dfbd0322c2f1a321505a5320f04dc31c132ee31bdaf9d319e342e31673d07315f0dca315de65d315708a131373757311656bb3107d3ae30dc869e30da716d30c2219f308f3f3f307c5741307b4870
  | 7, 13 => 0x3b8ce1873b62a3043b5b54cd3b5500ec3b4f8eac3b3ea1f73b22fa393b1c896f3afb863d3accac353aa1aa6a3aa0418d3a9cdd1a3a99cd023a8040e63a724be13a6372fa3a5377493a42c1953a1289703a123b9e39e585f839ad638a396cbe4d39652d8d395fbbed391f6c3e38f9f1d038f6b3ae38f5e0db38df448338de45a838c12eb93897499a3893beba389113b23889bf72386b5d3c3869282b384d9a7f384d6259382d8f77381d549c3805db1037bcbea537ba5ddd3754d5b537410a9537223166371fff3136fcf11a36e5af4c36d7cbaa369397e23685a83536817d76367921303652f416364f86a935db239335d91ad335ccf2f835c4726635a8cf6a
  | 7, 14 => 0x4288fb3a4266f78e4258c7cf424d62df423d3c4e41e4e5b741d343914197cdb1417ae7e74149b3cd41499acf40ff46db40fd5c8940e5bf5d40c36ce540be13f040ba3bb340b7d67f409137c8408708d24045670f402f62f53fc6f07c3fbcee743fbb12fc3fa0ec1e3f9fabee3f9db4ec3f96f1e83f84df773f5575473f4d583b3ee60e733eca17bc3e51fe3b3e3b5b583e256bce3e1439d73e066e433df657a43defb9ad3de6cc3b3d9d8ddb3d5db2783d4d45463d1f58a03d1bf2473d1bc8603cfbb5063cf461413ca233863c7fcf293c7eb0e93c5ebe1c3c08061b3c05e1c63bd23dc43bcc4b8e3bbb8b303bb3e5603ba453603b9f59253b9b0fb43b9517d9
  | 7, 15 => 0x485ac8da485720864852601f4831b49d481091ad480db59f48076a2147f6f31247ef597b47dc3ca447d3b82a47c65c0e47c2ddf347b9f59247b5fc0247a0c163479a6961479295b9478cd288473236674730b721472615a14710646846fadfea46da305e46da15bd46d95771465ec40946588d09463432254618925d460fca91460863bc45eb319d45cb854845bd00e645b5059c45a162614599525b457ce102456621344561370c4559b20f4545b8b0450d58f644f53a8844f2258444c58ca54477af8f444fa18844333198442c5ec643f9671443ce667f43bdd247437f917b4357527d43512912434d7d06433fa33f42fd434042e76906429786a6428e0b19
  | 7, 16 => 0x4eb287444eaa1c204e84270f4e8393474e7f95ac4e5a8cf94e3c11704e31041e4e2926384e10be834e0048744def43ed4de119ad4ddfac4c4dd9ec3c4d6d7cb44d37124a4d121f5c4d0e53624ce2a00e4cd3f7294cd1a7f84cacc4fc4c2c62d34bd65d2f4bb6a0f34b9c124d4b8b4c2a4b7d67564b550f714b50da444b4480574b0d46544aee95694ac6b2644aacdde34aac883f4a9c663a4a97a0934a8e4a264a4cd7ba4a477bf64a117e8249fdcc6249f621b149d837ae49cb1fe649b03c2b49af1127497b0913496451b74949db1c491357a74904d46948f0de5148ed8a9548be36e948acad0948a98b88489e7dbe48976cda4879ae554860daab485e935b
  | 7, 17 => 0x5679d043566c76805649c1b155f8209255e7a0d655e3586255c913fe5573259c55440dc25539a68b552e066a5529dc4954d7b0a4545e03ba545cd27954566bc6544853f65442b9e7542a9fec540efd8e540b553a53f8e5f4539e25065396465d5388ee415387857053857156535d66b75359b3fb53561912533d603a532862f05307657852bc8da352996d675291c637528cf08452857735525326505237fd6952143c3352131f6c5205fd8a51e456da51e1ba9751c24eaa51b72dd55141b62e513f899f510b3741510ac6f250fc017750e8a9c950d632f750af841c5076f2535073a025502eaa454fbc89ff4fb750c94f968dac4f1775264f09552f4eba6ac4
  | 7, 18 => 0x5f5fcfdb5f4a5e6d5f165cf25f00935f5ed1d7c75eb0206a5e8e1ede5e4f53365e4e7aea5e3abfd95e349bbd5e2d20ca5e1f58e85da496675d0c7e285cc5a5c95cb2738c5bdf82ff5bc6de3d5b8b47325b26af105b212d615b04eb6c5afb41155af14ec55aef23a75aedd26d5ad4e5825aca5d735a9fbe915a7c05d15a656b815a5f46385a4eb54a5a24f22f5a2448455a06035559cb15b459c808ea59bf3e1359a57c0a591887bd58fc5c9c58d6963f58bcfd2358b5a95e58a5bb28589a9cc45896b7bc58871ddb58814a3c58612ef158039e4a57c41e7d57b7bae8572f7d5b5710d06857106ce856f76e8856d73f1f56d56a0656c60c1156bdef5856ac9100
  | 7, 19 => 0x67f1d26067c3a34567bd3c87679b211f6780426e6773c1ad6752dea367283fb667108e5266f87fdc66e0f1df66c5605c667cc29c6678e449665b88f26658320f6653a3d966531f0b663392cb663192576625159d65e93dc065df9c0165dd7ad365cca1a36598c3d5656b230a6567abd66526b9a26520c23964c09cd964b7656c64747c22645e3d00645afafe6438425e6383c83263629167635d078c632a33a463087f966306cec262d8cb5d62c46bf962a636be628562b1627d29de623567bb622d0e0961f7222a61eea8e661dd38bd61d112ae61c69d9160fb4c5660d6c195607ce25b603fd012602ebcf1602bde886013f455600e0d006001d5a75f70fe2d
  | 7, 20 => 0x7233e9a871ebea7c71d3a028717d774a7114f9d6711403f8710fb16270e551cc70d8730870827fab707f3f84707dcbb8707671876f93c2616f72d3006f43ea976f309df76edf7c9c6e3d60666de2735a6d1b550a6cc215b56cb455396c649cd26c4a4ff06c383a706bcc8d236ba70ca76b9d21576b9ca6a46b9b9cb66b78b4ba6b6775526b504f2a6b3af8516b19924e6afb3f026ad97ffd6ad963c86ad542766ac5e7666ac4e77d6ac0491a6ab9236b6aab1d2a6aa680f36a9a4b056a86c4cf6a7bb2e16a6c21046a41b0736a3cf0056a0ced6c69904ec969901c8d6986998d69548d24692befcd68e0d73468ddca6368d02e2b68a3fc9b689777d8683ff7ca
  | 7, 21 => 0x7f5eda267f4a638f7e5eb0787e151cff7d9e80da7d4a419d7cfd1ef07cb55eb97cb0a8c47c9fbb307c6ce8657c3a52057c2e85b57c1294e07bd6da417bac4d1a7b103aa879fc07f679faa64479ef6f1079c6ea40795de8f1795af5387941415e791888ca78f5751a78d8d13c7881ab04786dfc59785ddb1277f91bf477d231ef77cbd1827734b5067732362376d0c1e376bbf7e376883f0f7603a2dd75e8794b75e78e8a7590c5d1755e16317537454074dd2a1a74d2faa674730a65743129e873ff5c9c73e7ee5673d54b2573c4e75773b59d93739f2b39739d6ef27367d91673609e9973241c627313649972b04c03729b2e07728a4963727f37757274b948
  | 7, 22 => 0x8b61a7168b3625d88aaa1a038a22a43e89dea0d689d7460b895b7c9f89562d408952d79489284873891c29458901afb588df16c188d6051288c885aa88ad1ada889e5b52888486d1885da74087d4a50f879112a48738119c872a371f86bddedc863595e3861a8582860042dd85aa1bc98577d8858574e55285646c2b84fccbd184b1beab8453f5e784135e9584013fe783f6625883eb706783b377ea83b31a7d83a92b84834bdbd4833dca22833c7e948263a1678247ddc4824705c4822349e2821cd3da81db2fca81957b35813e6f728128f3f380de33ee80d5b09b8080ab1d805199b48048f483803de5b1803070bd8000379c7fca39d47f8349fe7f7faf45
  | 7, 23 => 0x9d14bd429ca0aa3d9c029e899b5bb1f19b53791e9a470735996dd3cc9937be1a990ffb6b9905d4b798d0b39298a206619836ef26980f33cf97fd6b5a979e95799781008d96fce5c696ae3f2d95feb81b95c7433b95c2472a9555eef795546bd094e8795694dbd1b4949db4ff949a11839427350a941f7fc493d56e6b92f9ae4292d730699291bd31923619c091d39d7891b813ea917a50eb9121918a90943691906c6bd9900fa6579004c28d8facd3798f94fa008f69047f8f36d1908f2d48e08f1133548ee6b5b58ec351418eb88dab8e902fad8e4b49138dff31bb8ddbb8e98db72a9c8ceebfe68cea746f8ccad26d8c7cbb378c095adc8bd8adc78ba66452
  | 7, 24 => 0xae40f7faadcd7c31ad4fc582ad3be70cacfdeca1acf6fa26abf9e0bdabea6f0aabd61055ab377bdca9dbad5ca9c2e99ca9b19c58a9851227a9744f92a930a090a927f774a8fd293da8aceb64a890cc59a8612d33a778c454a7352dc1a721479da715035ca6ea9da8a699bdbfa54b1580a4f94880a4d4300ea4c25faea4234630a3b4a789a37f1985a32a47dca2a0d34ba26fa34ca2428056a23d3a6aa235e5eea214873fa1d1a3aea1c663c6a1b7e1a5a14f5298a13bd84ba0f982e0a0cfbfc5a0b0d0eba0a58af59f72a7ea9f31eb719eb1c3c19e68ddc59e60f45a9e36b0469e2954c09e0665df9deb9d439de491ff9dd97e959dd249f19d185a189d17cb68
  | 7, 25 => 0xca546425c91fbe5dc90dcec6c8c9026fc88bdcdec860298ac746e14dc72a8082c708d5a6c6d9a3e1c69e7be3c5b0e1c9c58eebc9c50fba8ac4cca2acc4b98e87c46e9559c43bc065c3583e79c3101f35c08ae272c088584abfb0bb14bfa61ebbbe769f18bd575833bd4f063abd16353ebc4e049dbbecc5edbb9f5d81bb6bf353bb35131dbb2415dcba8dc82bba535459ba11faf3b8997bc3b867cf20b80431b8b7f96484b7901f62b7672528b7517068b74f18dcb63e8ff7b6108d99b496566bb4603763b40748eeb3aebd22b2b5448eb2b4c599b2a00218b29e3482b2466a4cb1cb87d8b1838f47b177d426b176d427b10bd7a2af7e5c2daf552038ae7c8ff5
  | 7, 26 => 0xff1f3ecefd90ee05fc4e4806fb9c1d90fb50f6a5f821a1bdf760f6a9f55b511cf3e6b4a2f2f55546f280ddebee12c54deae36aa4e985868ae6711f6ae5c34f03e59d9ce0e52f1bf6e50cd6afe123be48dffb111ede9849e3dc7a461adbce27a9db27b5cbd98f9349d8bc4c27d7c698f7d76dd3b0d5d51448d558a97bd4eb7512d4a7a19ed475a5e5d466f399d43a869fd41e742ed3ff0dd7d2b65212d271ba71d257e8b9cd6d5593cd6cfe2dcb349801
  | 8, 0 => 0x116ebe31116979de111d5c611106cdc71101c9f510eee49c10dfc44d10af5719108a8de8106f5f36106602d20f970d4b0f1faec60f1c517e0eb2ba8a0ea161b30db6ae630db3a33c0d359d660d31a8270d2e3d660d2c2e290cf6d6570cda57470cd4669f0cd29d6b0cc838990c5bdf350c11c00d0bedd9ed0b8d2fd30b8bbf6b0b203b970b15b6280b0c603f0af1fed60ae68dfb0a8231890a5133e109c8d28f097037230907828d08cb2a3507f0d02407a389060790ca2a07852a5a07695452075d3abb07540f08052b8f9904be9b5d0499b2c10451cc9a0426a5410402104d03e5727602f5fddb025a06d3019bcd0d011dc73700f26ece009cec3f002f4827
  | 8, 1 => 0x24923197242a74e0241a19e7240e55d523f62a9c23937e852358f6eb22b3913a2238b79e2232fccd21d460ea214704ca20bd10b4204508b51f96edc61f505e561f28e87e1f1e75001db36f6a1da0f8bb1d43fbd41d42c60e1cc1ea541c7f660e1c02e4e51ad3e37a1ab4d5741a52295d1a51558f1a507ec01a3039c419edd2a919b15e6819959b0d1983ef5b196926bf194eea6e1917953718bc18ae189246be17c2485d17a485a0178028051741648716c885cc169f5cd9167506e114c25be7147be17a14445611141f8fdd13ec0a3313b478a2133606d912d88d1712cd736512a036a6126f593f126ac74e122bc8a911f546a611ecc40711c9fc59117fcfcb
  | 8, 2 => 0x443935d2436b49e542de074342a809fe41cd32dd41a234a6417604ab408d44063ff1a89f3fc0243e3f643da43f5575473f1911403eca17bc3eb72f933e51fe3b3d7b1e3a3d0bb5b13d084ce73ce7d84a3c8ae61d3ba453603b9517d93b8c25f93b6b92a338d4e1af3860df7e380b1a5e376a4f693661bf253652515a35db2393358f846f34bca48e33833edf3354954533513a6032c96d1e327c9e7a3263f9b831c32ec331b30d7c30d6b1692ff1212a2f21b87a2f1583e82ee5f83b2eb1aa0b2dbb214e2cf45da32c8995d12b7a0cc62b384c952ad2a9b42a5066c52a2da572292e66d92900b4f727a4a9782781934225e008592563fe192547379b24f1d90e
  | 8, 3 => 0x73793d2472f58c2c712a2db970519bba6e3ca8b56d42739e6bf5ec266a314b076a0e5a8069904ec9684ad96a67360e8c64bb1a6863e020e463d8096f62887401619f6a45611f6657608a602b6013f4555e4f53365e471a635c6c86d75c5597f65a9a33625a910ab559a57c0a58c7da5458652e3d56a658765619d07f53fc1e2653ad13b6532b31af5325690852d41b9452c6dafb52652dd552377d0751a2f1b55164663951529dc450a840dd5046c4424f85907a4f1c75a54e31041e4def43ed4dcff4e94d90f8004b8b4c2a4b43cfa04b0d46544a93910d4a258bc5497b091348be36e947e5621747aec13b45d1eda145c57163452de03144efaef6448b5842
  | 8, 4 => 0xb40748eeb25ec8e9b0b62913af359018a451de4ea4234630a3d3d878a184c90da0bdc985a05927dd9f574e1a9deb9d439de491ff9cf9c3bc9c0a3ca09b87d20b999e3acc9839f57d9790a9e097181da994dbd1b49406f9df93a06ffc93080b4c928a057690943691903af60b902d5b0c8f0252678cac4f718c0b847c8b3625d8895dd9a188c3fb85872633628646d6de84135e9583b31a7d81a2fbbd8124f5e7810644fc804dee4d7f2d59fd7f1e4fa97ed5e67c7e67abc27dc3c7c37ab727867a7938dc7a5bb7ea79fc07f67937382478ba6f2e77cbd18276cf8eee76abcfae76518918764d3db575a3370774e1c74f740279ad73f742fa73be14ec739f2b39
  | 8, 5 => 0xfe96364ff98cef47f6a010b9f452118af179c596d9e2caf7d4c65289d43a869fd3f12e28d271ba71d118e234cedaf033c90dcec6c88323f1c708d5a6c68acfd0c66c1ee5c6457565c43bc065c242cba7c08ae272bd4946fdbcc7244bba47a138b96ac126b9653685b7acf0ed
  | 9, 0 => 0xc708d5a6c68acfd0c43bc065ba47a1384e31041e44efaef6448b58423d084ce7196926bf17a485a0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x81215093010010242992602005250d430c04004898a6218000015310c5300
  | 5, 0 => 0x60182400000000000001800000000000480000000000060000009192402000000a43480c0000000000028000000000005000000000000a0000000000020000010a8690080000000000050012a82a0860800044c5310c00000000000004000000090d201000000000001600414c9320c0000000000000400000000000080028a641926000000000000038000000000004801894310d3010029286a186020000000000020000000000005800d5415043046ca0a8a0828140043549430c0c0064a02641800010d5250c304
  | 5, 1 => 0x4000014043480c000021a86100800000000000700000a021a4020043549430c2800000000000580085205093012ca128a1028140043549430c0c002aa1284182000000000000d0021aa2a18608000000000001c0086a8a8618200000048c82030000042a12402000000000002400000000000580000214c9201000000121240600000000000300000000000060000020509201001928099060000000000000380064a0a64180000d542508301001928a990606005250d430c0c0086a9286180800000000000e
  | 5, 2 => 0x1aa84a106060035509420c1000000000000280000000000080021aa4a186140000000000014000000000002800000000000d0012262988600005150d430c10006299242980000c1324813000000042a1840200000000000140000004869008010d5150c30400000a021a40600000000000300000000000040000000000002003128621a60600404c9320c0000001924290180000000000090030a8621a6140000000000030000000000001000d5415043040021aa4a1860600000000000080000000000058000000000007
  | 5, 3 => 0x21aa4a1860200000000000340086a928618080000008c92030000000000016000000a324804000000000005800000000000b0021aa4a18602000000000002c0086a9286180800c9454c8303000006480440200000000000221ac2a2860a02000000000000800000000000040043549430c10000000000001800000000000100000032124020015509420c1000849aa841850000000000005000008481c40200000000000040086a928618200000000000070000042a1240200000000000200000024841008010d5250c301
  | 5, 4 => 0x29092010000000000006000010c04880c000001c8690180085058813010010a09102602000000a434804000000000001000000000000f000000000000200000c90388040000000000018000000000001000000000001a0020485038c04000000000005800004200e2030010a409926060000000000034000000000005800000000000b
  | 6, 0 => 0x180000141430804000021a86105000004350c2040000000000018000008143480c000010a86100800000000000c00000000000040000000000030000002407101800000000000200000000000080000000000008000028086900800000000000b000006281c40600001494308040000000000040000000000002000006481c4000000015048828000000486100800000480a201000000000000c000010d028810000000000006800005150c2010000000000012000000000000c0000000000060000004881203
  | 6, 1 => 0xa2a184060000000000040000001407100000000000000800000a0a18414000000000000c00001aa42900800000190c204000008621a402000000000000800000000000180000028022000000000000004000001620480c000000c4090080000018122030000007102408000014943080c000019264100800005150c20a000008490240200000c5214800000000000003800000000000c0000000000002000000e214804000010a84901800000000000400000a2a1840200000121048280000182071000000005881204
  | 6, 2 => 0x1c000000000002c000028886900800000000000c00000000000040000000000024000010a8090080000000000020000086a18402000001241480c000000000002800000000000500000000000120000000000040000010262901800000540e2010000009192406000000000000400000000000380000018122010000048988400000000643480c00001028490200000204c9203000000521a4020000000000008000002440900800004348120a000000000000000001491048100000292861008000000000003
  | 6, 3 => 0x40a0a408000014443480c00000000000500000018c9200000000000001a0000000320400000000000000000000480a203000000000001200001094208100000292801018000004841204000008220a40600000162148040000000000060000000909203000000000000600000000000140000280869018000020485201000008490a4060000000000008000021a0910200000000000030000000000004000010d430804000000009080800003240620000000a090a4060000115204810000000000005800000180e20a
  | 6, 4 => 0x42a0240600000d542081000000000000100000000000060000000000018000008501880c0000000000078000000000002000000500440600001094208040000282861008000004909201000000000001a0000000000040000002407101800000280e20400000000000020000115310828000000c60900000000000000000000090044020000145400804000002c40905000005050c2010000020a184140000012038810000000000003800000000000000000a021a406000000000002c0000212409050000000000000
  | 6, 5 => 0x60000000000008000000000003800000284120400000a4a18402000000000000c000002442901800000501220300000000000000000081038804000000000001000000388520300000a4a00406000000e2048100000004051000000000000008000000000001600000120388280086a92861820000035412201000008282441400001140388100000024409020000000000009000000121a4060000144434804000002401101800000000000c000000000000a0000000028400000000000008800000000000f
  | 6, 6 => 0x826098a60000000000000280084a2840982000005150c20a0000000000012000000204880400002828610500000049092010000001014408000010541080c00000000000100000001081010000042a124060000000304400000000000004000000000000c000000000000e000000001840000000000000100000000000030000005082408000000000001c000000042880000000000000100000000000040000000000008000019264101800005010d203000000521a4080000081424804000021a861018010d5150c304
  | 6, 7 => 0x4000000e04880400001aa821008000004885201000000b1024080000000000024000001407105000000290520a00000011924020000081018804000019264100800000180e2030000009102414000000000004000001aa8410500000214c920300000000000100043545430c2800000000000100000000000050000009102402000000e02880c000028a641018000035500203000000901c402000014132080c000021209105000000588120a00000000000120000000000038000000000004800000010c10a
  | 6, 8 => 0x3102406000000203880c0000000000020010d5150c30400000000000160000000000004000000064080000003240e2010000000000004000008503880c0000000000050000000000000000000910a40200314c9214c00000021886900800000480a201000000110a4020000000000034000000000008800000000000300000a2a1840200000000000080000000000018000051508204000000710a4020000000000020000021240905000000000000100000072124020000012018828000002c429008000000000000
  | 6, 9 => 0x21aa4a186140021505424c1000000000000500000000000010000042a184060000000000008000028a40905000000010410a00000000000100000000000008000020a60100000d94508130a000008288241400000d5420810000000000006000000390d20300000070144020000144434804000000405100800000181220100000000000160043549430c04000000000006000000000000200000848144140000000000004000010a84900800000190c20400000000000100000012018810000000000005800003548120a
  | 6, 10 => 0x120000000000004000010284901800000188120a000006aa10402000000e43480400000000000200000000000030021aa4a186080000085424804000002442900800000380a20100000000000200000000320400000000c0910500000324c520000000000000000000000324400000018a40902000000390920400000032124020000000000030000002403102000000180a20a000000000002000000000000080086a2860982000000000000c000004098240000000000000300000282861008000035500203
  | 6, 11 => 0xd541080c000000000005800000290d203000000000000c0000000000034000002a091008000000000002000000000000400000000000040000000000048000001909204000000001c2000000000000024000029286102000004310d2040020a8a08260800000c901880c00000000000300000000000080000084902406000000a314800000000084882000000480a2030000000000010000014542080c00000000000600000454812040000000000010000010d20480c000021a051008000020509204
  | 6, 12 => 0xa021a406000000a104810000000000000800004340a20a00000000000040000000000030000018260100000005150c20400000a021a402000000000003400000000000000000000000040000000000012000000e02882800000000000300000000000060000000000018000000a00880c000000000004800004310d201000000921a414000014943080400000000708180000048c9201000008621a40200000c9028804000000000008000004350c20a000008680c406000014543080c000000000000800000480620a
  | 6, 13 => 0x24202000008542480c000001c42901800000480e201000000a824408000010d43080c000020a82101800005250c201000000000001c0000000000028000000000006000000080e2000000000000002000000000002c000021a86101800003550020100000429024020000012104810000000000004800004140620a0000007014400000008142480c0000000000068000020406204000000918a402000000e00880400000820510200000434062010000009014406000000000002000000000000480000028c5203
  | 6, 14 => 0x43545430c280000000000038000000000009000000000000a00000120188100000000000080000000000001000000100c4020000000000008000000c64900800002150920300000010244020000000000008000001c2090500000424812030000000000004000010d204828000010284901800000000000200000a2a00402000000000003c000021a861008000000000001000000000000000000000000180000000030800000051101201000000000001800000000000080000000400800000000000002
  | 6, 15 => 0xa221a406000001620480400000000000580000000000090000000000008000008104880c00000000000100000018812040000000000016000000e20480c000001c40900800000000000300000000000180000000304400000000000001800004250820a0000009014402000000600880000000000000000000000000020000000218206000000000003c000000000001000000000000800000000000080000006028810000001462100800000000000300000072124060000000000024000001c091018000000000002
  | 6, 16 => 0x180000000000004000000000004000000000000c00000000000040000000000020000000000006000003240e20300000000000160000012038810000000c849018000002806204000000b102406000014943080c000000000006000000010410100000091024020000000324400000000000000000005010d20300000090144020000000000028000021a09102000000000000200000a2a184020000141214810000002c40900800000080a201000000000001600000000000040000000000048000000000004
  | 6, 17 => 0x908241400000d4048804000028a40900800000000000e00000a4a0040200000122048280000000000060000000000001000000310240200000000000300000000620800000000000002000000710a4020000000000040000012a031018000004881203000000000000e000010d43080400000000000800000000000020000084a10406000001200880c000000000001000000000000b0000007004406000014943080c000000c40900800000000000c00000a421a402000000e104828000000000000800004350c203
  | 6, 18 => 0x40000095400804004ca28209820000000000007000008681c4140000000000008000000409100800000480e20a0000000000012000005504880c000002486901800000000000d0000086a1841400000c531080c000001c42901800000000000d0000000000016000014043480c000000000001000000541220300000a0a084020000016204828000010a071020000051101203000000921a406000000000002c00000828290500000000000030000000000000000014542080c000029286105000005050420a
  | 6, 19 => 0x901c4080000012028804000002c409018000000000007000000000001800000000000080000000000010000035481203000000000000e00000000000080000000000010000000000003000000918a406000014141081000002824290500000300c1201000000901c402000014543080c0000000000060000000812203001b28a0826080000002028800000000000003800000000000f000000720a406000000204880c00002808690080000514812040000042a12402000000000002c00002284090500000414c8200
  | 6, 20 => 0x180000000000030000001c4290180000205092030000000000006000000000002c000001407100800003550820100000000000060000000000004000001c03100800000000000c000000000001000000162048040064a0a6418000000000000030000003024414000000000001c000018a62100800000384120a000000710a402000000e048828000000000001000005150c20100000a2902406000000000004000000000000500105434c5304000008a9024020000000000024000000009080800000380620a
  | 6, 21 => 0xa221a402000014143080c000000000003800000000000b000000000000c0000012204804000002442901800000010410100000091024080000000000030000022a6410080000000000020021aa4a18608000014542082800000000000100000000000010000000000004000000e028810000000000004000004110520100000000000120000000000030000000000001000000000000100000050244080000006028828000008209105000000390520a00000000000120000085300804000010a091018000000000003
  | 6, 22 => 0xa4a18406000000000002c000021a8610180000254062030021aa4a18602000000000002c000000000001000000000000b00000a2a184080000095008804000010284901800005250c2010000000190202000000000002c000001c6490180000000000090021aa4a18608000000000000c000000086081800004500e203000000b102402000000000002c00000000000380000525042040021aa4a18602000014943082800000008488080000000c910000000000000040000000320400000010242900800000280620a
  | 6, 23 => 0xb10a406000010d430804000001c42901800000000000c0010a629926080000114104828000000000001000000281220100000a0a10402000001202880c000002440901800000380a20000000000000060000000000008000000c0710500000324122010000003102414000000232480c0000000050800000000000003000000000001a000000000003c00000000000600000214122010000009212402000000000000000000000000400000000c0100000000901c40600000c431480c0000000000010000000000006
  | 6, 24 => 0x19220200000123248040086a9286180800000480a20a0000042a124020000141430804000008282902000000290520300000a2a1840800000000000180000000860818000002812201000008621a406000000000002c000000000003000005250c201000006490a40000000000000080000000000008000025504203000000000000800001090388040000000000010000000000007000000000000e0000000028400000000c40900800000000000800000629884060000000000004000000000000000000000000c
  | 6, 25 => 0x8a990402000000000002400001a8091018000000000004000008a10a4020000000000030000021205100800000004110000000000000080000002028804000002c42901800003240a200000000101c402000000000002c0000000000010000001909201000006aa104020000016214804000000000001000004300a201000000901c41400000c8324800000010a011008000000812201000000301c41400001014008040000000000038000000000002000000000001c000000004840c00001a005100000000000e103
  | 6, 26 => 0x910a4020000140434804000001c86902000000000000900000a0a184140000000000010000000464900800000390c201000000919240600000000000080000000000000000000000010000008621a408000000a038810000000000003000000381220a00000010144060000054038804000021a86100800005250c20400000050244020000002018828000018a07101800004350c20400000a4a18406000008543080c000000000000800000384120a0000000000010000000a0388040000004051008000000000003
  | 6, 27 => 0x1800000000000400000000000010000000000002000004090a4020000012038810000029286100800000280e20300000629924000000000000030000000000002800000480e20100000000000040043549430c0c0000000000050000003802200000000920a4060000000000008000021a07105000004240e20300000a090a408000010d43080c000012a091008000004885203000006aa084020000000028400000002442902000005050c20a0000000000008000000e404804000021a861050000000000001
  | 6, 28 => 0xa4a18402000000202880000000000000080000000000070021aa4a18602000000000002c000000000000800000280620a0000009014408000001203880c000019203100800000010d101000000901c4080000000000024000000000006000000480e20100000000000040000000000024000000c0110000000414c8200000008621a406000010c434810000000c0710180000505042010000000000018000010d430804000000000003000000000000c000000b102402000000e2048280000102829050000000000002
  | 6, 29 => 0x8680c414000010d43080c0042a0a84982000004310d20100000a2a184020000000008400000012a82100800000000000100000000000180000000000030000000060880000005250c2030021aa4a18606000001621480c000000000006000000000000200000002182060000000000008000000000004800000000000c000000000000e000000000002c000028264101800005050420400000a421a4020000000000030000000000004800000280e20100000a4a1840600000000000380000000000008000000000002
  | 6, 30 => 0xa4a0040200000004344040000218051018000000000002000006a024414000010c04880400000240710200000000000020000086a18406000000000000c00002824290500000324c8200000000120240600000c9028800000021a86101800000480e203000000000001800000c9320800000021a07105000003240e2000000000000020000010d43080c000001c05100000000000000c000000000001200000000000340000000000060000000000003000000000001200000000000300000024071008000000000002
  | 6, 31 => 0x18000000e028804000001c869008000000000002000008a9904060000141430810000028242902000412048530000000649904000000002324800000000000001000003240e2030000000000014000000042440c000000064880800000000000f00000649904000000000000010000018a031018000002901201000000921a406000014843480c000019205100000004350c2010000000000002000010d04882800000000000180000324c8200000000001c20000000000000080000000000020000000000008
  | 6, 32 => 0x3000000000000100000000000020000086a184020000000000004000002407102000004341220a00000000000180000000000030000019207100000000000000200000000000180000149430804000022807100800000000000c00000000000180000000000030000028a861018000000000001
  | 7, 0 => 0x21a206000000e008828000000000005000000000a103000000010a2080000000204404000000086882000005250c20300000001822020000000000030000000040881800000000610a000000000001800000000000280000000848820000021509201000000001c20200000000384100000000000080000000000004000000001420200000002144040000000070850000000081104000000000000a0000000028404000000000003000000380a20a000000000000600000020188280000000070808000020509204
  | 7, 1 => 0x2420800000003204000000000408818000003881201000000021a2020000000424410000000405102000000000000e000000000000800000d5104810000000084880800004540e20a000006080c4140000000324404000000064882000000000a1040000000000014000014143080c000000060081800000000610a00000000000060000081018828000028a861018000000085103000000020a202000000040440c000000009080800000080a20a00000000000100000000000000000000007082000000000e10a
  | 7, 2 => 0x20a2140000000000000000000082885000001040a204000000021a214000000000002400000000908080000324412040000000024214000000003840c000010203102000000000000e000000000c2080000000000000000000084882000000000000100000000000120000000000040000001c40900800002050520a00000a0a18408000000030040c000000000006000000000000000000000000100000000000008000000000005000004350c20a00000000000040000000000028000000084880800004350c204
  | 7, 3 => 0x20a202000000e4308100000000000028000000006101000000021a202000000000001c000000007080800000480a203000000000001e0000000000030000000042880800000080a203000000000c206000000041440400000004288180000000000100000000014200000000031440c000002c2090200000000000060000000212214000000002840c000000c8490200000000000070000000000004000000000840c000000001081800000000e104000006a824406000000000001000001820510080000048c5204
  | 7, 4 => 0x2182020000000430404000000000005000000008110100000000000060000000314428000002403102000000000000a000008681440600000000000080000000608800000000000007000000010a2060000000000008000002407100800000000e10400000070044060000000104428000000000002000003250920a00000001022000000000038400000001c0310200000000061040000000000006000000042442800000000000000000000121040000086a18408000000002840c000000009082000000000e10a
  | 7, 5 => 0x12000000042442800000002488180000001001010000009004406000000e204810000000c40900800000000610a00000002182060000012028828000021a8610180000001051040000000100200000000020440c00000000308200000000000090000000082208000000000000c000000003085000000001210400000000000180000000434428000021a861008000000000004000000b1024020000000048428000000000000800000010d103000000001c20200000000484040000000000018000000000006
  | 7, 6 => 0x21a20200000000000280000000868850000000006103000000018a206000000002841000000000000080000000c01030000080824402000000004840c000000064080000000000e10100000091024020000041430828000000009080800000000e1030000000000008000000004841000000004288080000001041040000000000002000000020440c000000c40900800000088520a00000000000040000000000000000018a82905000000001210a000000021a2020000000414404000000000001000000000e104
  | 7, 7 => 0x1c200000010d43080c000000000003800000000e1030000040a124060000000000028000000007081800000000000900000000000180000000000000000018a05102000000000e10100000001802060000000000010000000086081800000000a10000000000000120000000000030000018a07105000000000a101000000020a206000014443480400000008288500000000811030000000000018000000e20480400000000908180000000c8104000000000c20000000000000100000000648808000000000009
  | 7, 8 => 0x18000000043442800000140910080000215092030000000000004000000000840400000000708180000000c910300000000000120000000000020000028086905000000000e103000000100c408000000000001c0000000820818000000000003000000000000000000000000000000000408808000000000004000000008220800000000184100000000860818000000000002000000000000800000c9424810000000009081800000090c2040000000000012000000004840c000000009081800000000a104
  | 7, 9 => 0x24214000000000002400000004088180000000000060000000000002000000a0188100000000070800000000000003000000021a20800000000000300000000030808000000012103000000021a2060000000028400000000086882000000090c2010000000218206000000e028804000029286102000000480e20a000000000001800000c110481000000000000600000000121010000040a124060000000018400000000062881800005048520a000000000001400000412048280000024071020000000012104
  | 7, 10 => 0x6000000043040c000000082880800000000610a000000001c2060000000018404000002c20902000000001210400000000000180000000000008000000040882000000010c103000000000000400001414308280000282861050000000012103000000000c2080000000028428000000009080800002150c201000000001420200000000000400000000000000000000000002000000021a208000000e43080c000008282902000000001210a000000a81c4140000000324410000001c20902000000000e101
  | 7, 11 => 0x10a214000000e008828000000084882000000000000c000000001c2080000000038400000000009080800000000e10300000000242080000012104828000000009082000000380620a00000002102020000000048410000000000003000000010510400000000000060000000314428000020205100800000001210300000000000100000000000024000000000001000000008510100000000000020000000000030000000040881800000000a103000000019020000000000184040000004849050000000085101
  | 7, 12 => 0xc2080000000048428000000040881800000000000200000000000040000141124810000000000005000000000000c00000000000060000000400404000000007080000000000610a00000002182060000000008400000000005081800000010c104000000020a2140000000038404000000000005000000000000900000001822020000000018428000000000002800000010d101000000018a208000000000840c0000000000020000000085104000000010220200000162148040000000408820000000000007
  | 7, 13 => 0x901c40600000000000240000000608800000000000008000000018a200000000001840000000000000800000000851010000000000018000014143080c00000000708200000000000010000000102202000000e028828000000064880800000000000600000002122060000141430804000000062880000000000000b000008a01c406000000e028810000000000001800000001210a000000710a4060000000008404000001c01102000000180a20100000001802020000000204410000002c20902000000010d101
  | 7, 14 => 0x242140000000000020000000007080800000001210400000001022060000016204828000000001080800000000000900000002122080000000204428000000003082000000008510a000000910a40600000004244040000000000018000003802201000000008221400000d42048100000024011050000000000006000000010a202000000030440c000000000006800000010910a00000001882020000000000008000001c09102000000010c10a000000010a206000000000003c0000000050850000000002100
  | 7, 15 => 0x91024060000000048404000000000001800000480a2040000000000006000000031441000000000308500000000c1103000000000001800000123048280000000050850000000002103000000001c206000000004840c000000003080800000000001000000408244140000000038400000000009081800000000a1010000000014208000000002840c000000001080000005050c203000006a9024080000000048410000000042880800000008110400000000000160000105214828000021a861008000003885201
  | 7, 16 => 0x9212408000000030440c00000000000180000000851010000020a0a414000000000002800000000508000000000c510100000000000060000000000010000001c60902000000000000400000000000060000012204810000021a01105000004340e201000000000001600000000384040000000090818000000000003000000018a200000000043440c00000000108180000000000070000000000018000000003840c00000000708500000000c510a0000000024214000000032040c0000000000030000000041103
  | 7, 17 => 0x24208000000021440c000000007080800000480e20a0000007014408000000004840c00000000000500000000c9103000000000001800000003244100000000000050000004885201000000001c208000000032440400000248490080000000061040000001024408000000000002400000000000180000008122030000000102214000001201880c000000001080800000000000300000000000020000149104828000002401100800000000a100000000a8244060000000028410000000009081800000000000a
  | 7, 18 => 0x10000000031440000000000000180000000c5100000000010a2020000000314428000000040881800000000a1030000000218214000000000003c000002a07100800000000e104000000001c206000000043040c00000008288200000039052030000001024406000000000000400000006488080000001091010000000000008000000032440c000021a09101800000000000a0000000000014000000003840400000006488000000001051010000000000000000000021440c000000084881800000000000f
  | 7, 19 => 0x21820800000001044280000000000008000035481203000000000c20800000000284000000000070820000000000004000000908241400000000484040000000000040000020509203000008680c4020000000000028000000009081800000008110a000000002421400000002044100000000090808000000000003000000001420200000004304040000000000040000000081104000000001c214000000021440c000000000001800000000000f000000918a4060000081304800000001c031008000000000004
  | 7, 20 => 0x1c20600000c13148000000000090820000000100103000000010a202000000000003000000000000500000000000010000000000008000000002440c00000000308500000000000030000000182200000000000003000001aa409050000045081203000008a10241400000000000040000000840820000000081104000000000420200000814248280000000000018000020505203000000021a206000000000003c00000008688080000000c510a0000000000014000000040440c0000000000070000000002103
  | 7, 21 => 0x420600000020488280000000070850000000109104000006480440200000000000300000000868808000000109101000000021a2020000000028404000000009081800000010c103000000000000800000000084000000000000018000000000008000004a824408000000000002c000000000002800000004110400000002122060000081424810000000082881800000000e10100000000000020000000000028000000009081800000000000a000000718a40200000000184040000000000070000000000002
  | 7, 22 => 0x19020000000c5414810000000000006000000000000800000000000140000012038828000000001081800000000000500000000000060000000038410000000000005000000000000100000001822060000000038404000001c20902000000000e10100000000000020000000000014000000082085000000001210a00000001822020000000000024000000042881800000000610400000000000020000000204428000000009085000000000000e000000000000c00000120388040000218031020000000000001
  | 7, 23 => 0x64982400000000000000c000018a829050000000081104000000000000200001454308280000000408818000000006101000000021a2020000000000028000000009080800000010d1040000000102202000000020440c000000042882000000000a10300000428244060000000430428000000007080000000010410a00000000000040000000038428000000007080800005050c20400000000000020000000048428000000000002000005244120a000000000002000000004144280000000000020000000000005
  | 7, 24 => 0x82208000000000000c000001c05100800000000000300000000000140000000320400000000005081800000000000c0000000102214000000e104828000020a8490200000000851040000042824406000014520480c000000080080800000484120a000008a10241400000000000300000000000010000000000001000000001c21400000000000200000000000060000000000000000000000420000000000384100000000408818000000000001000000000000200000000000240000000000010000000109101
  | 7, 25 => 0x24202000000000000400000000508080000000000040000000218202000000000000c00002180510180000001011010000000024202000000043040c000000000003800000000000f00000000000040000000000020000002c2090500000000c01000000000108200000000004840c000000000004000000000000200000000242080000000214428000000000004000000000e10a000000000c20000000000000400000292861008000000041104000000000001400000000184040000024031020000004881203
  | 7, 26 => 0x100c4140000000000008000000007080000000010d101000000002420600000002144040000000248820000000081103000000001c20200000000284040000000000018000000000002000000010a2060000000028428000028286100800000000000400000000000160000000048410000001c4090500000205012030000000102206000000000002c0000000050818000000000004000000b10a406000000020440400000000000000000000121030000007102408000000004840c000000007085000000000a10a
  | 7, 27 => 0x40000000048428000000064881800000001210100000a4a184080000000420404000001c0310080000001001030000000000018000000001840c00000000000180000000c5101000000021a20600000000284280000004429008000000000009000000900c414000000043440c000000000000800001040a20a0000000102208000000032440c000000003081800000010110100000000822140000000000008000000000006000000000a100000000002420200001414308100000000868820000000104103
  | 7, 28 => 0x21a2080000000048410000000000002000000588120400000002182140000000000024000001c82902000000000a1040000060a024080000000000008000000000001000000181220400000000000060000000000008000002405101800000000e10a00000000242020000115104810000000000005000000000000200000000000040000041414810000000000001800000001210300000001902000000000048428000001403102000005250c20a000000000000800000003244040000000000060000000000001
  | 7, 29 => 0xa0a18408000000602882800000000708500000001091010000000014200000000000840c000000000002000000001210a00000000142080000016204828000002440900800000000000400000000000020000000320410000000001081800004348120a0000000004202000000004840c000018a429020000000000006000000b1024020000000000004000000000006000000010d1040000000024208000000004840c0000000000018000000000002000000001c2080000016204804000000000005000000000a104
  | 7, 30 => 0x400000000284040000000000028000003806203000000001c2080000000038404000000064880000000000e101000000710a408000000a01881000000000000080000000c91000000086024408000014943081000000004288180000000c910300000000000040000000214404000000000001000000000000400000000000060000000000004000001c8090500000039092030000000000004000000040040c000000c4090080000000121040000000000016000000e20480c0000000000018000003885203
  | 7, 31 => 0x1022060000000000004000000000001000000000000200000000242080000000214404000000040882000001050120a00000000000160000000000030000010a029000000000000009000000000001800000000000040000000848818000000085103000000000001800000000484280000000000060000000012101000000b0824080000000000030000000020880000000000000c000000021a2080000000038428000000009080800000000000b0000000000002000000030040c0000000070850000000002101
  | 7, 32 => 0x242020000000038400000000000006000003240e20300000a0a18414000000000003000000000000480000019092030000000000014000000021440c000000001080800000588520300000031024060000000000028000018240901800000010c10100000001822060000000000004000000007085000000000000c00000000000180000000028400000000086085000004548520100000000242080000000000008000000000002000000010c10100000002182080000000430404000001c01105000004500e20a
  | 7, 33 => 0x10a200000000000840c000029286101800000008110100000429824020000000048428000000005080800000000000400000000000160000012028804000000000006800000000000300000000822000000000000004000000000002000000010c10a0000040824414000010d4308100000000090818000000012104000000018820800001412148280000000090818000000000001000000001420000000002144100000000070850000000012103000000000001a0000000038404000000000005800000000e10a
  | 7, 34 => 0x102202000000e048810000002401105000000000000200000000000180000000008404000000084082000000384120a000000010220200000003244040000000000060000000109101000000001c214000000004840c00000000708080000038812040000000014202000000000002c000019220905000000000e10400000a4a1840600000000000300000192011020000000000006000008681c4080000000000000000000064880000000000a103000000001c200000010c04880c0000000070800000004841204
  | 7, 35 => 0x2182080000000420404000000000000000000480a20a00000000000080000000000010000000005085000000000000c00000000000140000000324400000000080880800000000000c0000000082208000000000000400000000000380000000121040000000082214000000012442800000004088000000000c9103000000000000200000000000280000000030850000000012104000000010a202000000000003c00000000000580000000121010000000000012000000042440c000000001081800000000000c
  | 7, 36 => 0x14200000000003840c000000000005000000008510100000000000180000000320428000000000006000000010c10a000000010221400000d421480c000000000001000000000e10100000000242020000000000010000000000005000001040a20a000000a824408000000000000c000000000005000000000000300000001822000000000000010000018a029000000000006101000000001c208000000202880c000000000001000000000000c000000001420200000000000300000082051020000000081103
  | 7, 37 => 0x2420200000000000040000000000060000000109101000006a0244080000000018428000000001081800000000e1030000000218214000000e21480c00000000000600000000c910000000000000080000000038404000000000004800000000000c0000086a18408000000000840c0000000000000000000000001000000901c40200000000484100000000840808000000085104000000000000e000000e018804000021a86101800000008110100000000142000000000000004000000082885000000010c104
  | 7, 38 => 0x180000000028400000000000005000000000e10a0000000000000000000042440c000019220902000000380a2010000000082202000000003842800000000908180000001091010000000000002000000003840c000000007081800000480620100000000000160000000424404000000000006000000000000000000000042020000000324404000001c40902000000000000b000000021820200000000000300000000070808000000000004000000001c2080000000434428000000000006000000008110a
  | 7, 39 => 0x1c20200000000000080000202031050000000000004000000000001800000000000200000000000080000000085101000000021821400000000484040000000640818000000104104000000000c2080000000028400000020a42902000000000610a000000001c2020000000000030000000009081800000010d10300000000000160000000324404000000000007800000000000800000000142000000000104428000000064081800000000e10100000000000180000000000030000000064882000000000e103
  | 7, 40 => 0x8699240800000003044040000000000018000000109103000000021a2080000000018428000000000000800000000e1040000000102200000000003840c000000000000800000000e10400000001902000000000000024000002c4090080000000121010000009082408000000030040000000000000280000000c9103000000021a2020000000000010000000000007000000000e104000000001c2000000000430404000000000000000000000e10100000000000040000000000028000000000001800000010c101
  | 7, 41 => 0x60000012038804000000003081800000000e10100000000000080000000000004000000000000000000000000a000000001c208000000000003c000000000007800000000000300000000000000000000000028000018a64902000000000610a000000001c2000000000048410000000000000000004540e20100000000000180000000000020000000000002000000000e1040000000000014000000000001800000000000080000000000040000000000018000000a008800000000000000800000000e10a
  | 7, 42 => 0x20000041414828000000062081800000000000c00000030244080000000000008000000007081800000000000c0000000000006000000e018810000000000005000000010110300000000000040000000000008000021a03102000003541220a00000001822020000000430404000028242902000000000000a00000000000120000000038428000000000000800000008510000000001922000000000000000000000060880800000000000300000000000120000000028404000008205102000000010c101
  | 7, 43 => 0x10a2060000000000010000000001080000000380220a000000000000800000001044000000000070818000000101101000000010a2060000000028404000000005080000000000e104000000021820800000000000380000000090818000000000008000000000c208000000003840c000000000004000000380a20100000a4a184080000000000024000000084080800000000000f00000a090a414000000043442800000000000480000000000010000000014200000000e02880c0000000000048000000000002
  | 7, 44 => 0x242140000000048404000000003082000000010c10100000000000140000000104410000000005080000000000e101000000010221400000003144000000024429020000000006104000000010a20600000000000240000000000050000043485203000000021a2060000000000008000020209105000000010d104000000001c202000000000000c000000000001800000000000c0000086a184020000000000004000000000005000000001210a00000001022020000000000030000000000001000000000a100
  | 7, 45 => 0x1922000000000038410000000086881800000000000200000000000040000000000030000022860902000000000000c000000001c2020000000000010000000009085000005250c20a000000021a2060000000038428000021a8490200000000000030000000000004000001232480c000000001080000004350c2040000000024208000000003840c00000004088500000000c11000000000000002000000043442800000000708180000000000070000000004202000000e028800000000080880800000000e104
  | 7, 46 => 0x1c2020000000000004000001c09101800000000000a000000901c402000010d4308100000000000060000000012104000000021a2060000012104828000000042080000000010c10100000000000060000012038810000018240905000000010c1040000000000006000000000000c0000000000010000000006104000000001c206000010d04881000000000908080000000c5101000000002420800000002144280000000648818000000000002000000001c202000000000000c000000007082000000010c10a
  | 7, 47 => 0x242080000000314410000000009080800000000a10300000000142060000000104400000000000006000000000000c000000001c2020000000000044000000000002000000000e100000000001c2000000000038410000000007081800000380620a00000000000180000000038428000000009080800000010c104000000001c2080000000048404000000040885000000010910100000000242080000000038410000000000001000000381220300000000042060000000000030000000000001000000000a101
  | 7, 48 => 0x8400000000064880800000010c1030000000000014000000000000c000000040880800000000e100000000100c4140000000000008000000040880800000008110a00000002122020000000038410000000007081800000000e10a00000000000180000000018400000001c40902000000000e1030000000014202000000021442800000000000180000000000020000000000002000000004840400000000908200000000000030000000000004000000000003000000000708180000058c1204
  | 7, 49 => 0x190200000000043440c000000009081800000000000c0000000000018000000000000800000000000100000001051010000000014200000000002840c000000000002000000000000c000000001c2140000000000008000001c01100000000010c101000000001c20600000000000040000000090820000000012104000000019020600000004304280000000050800000000012104000000021a21400000000000300000000000010000000000008000000000001800000d404880c0000000000010000000000003
  | 7, 50 => 0x1c214000000043440400000008688500000000000010000000024208000000a04880c000000000005800000010d10300000001922020000055038828000000000001000005048520a00000a4a18408000000003842800000006488000000000000080000000000006000000000000c00000008688180000000c910000000002122060000000048410000020a84902000002540e20100000000000060000000048404000000c01100000000480e20a000008299040000000120088280000000090808000025412203
  | 7, 51 => 0x242020000000000024000000009082000000000e1030000000024206000000004841000000008608080000000121010000000000006000000010440000000004288000000000c9100000000000001e000000004840c000000005080800000000a101000000001c2020000000000010000000000007800000001210a0000000000008000000004840c0000000000010000000000001000000001c2020000000038400000029286100800000000e100000000700441400000120088280000000090818000002806204
  | 7, 52 => 0x1e0000000000030000000000001000000000a100000000000000400000812148000000000070800000032485200000000000001e0000000324400000000084880800000010c10100000000000020000000018428000000064880800000000000c0000000192206000000004840c000000000001000000000000a000000008220000000003204000000000000058000000000001000000000001400000000284040000000050800000000012103000000001420200000004304280000000000058000000002100
  | 7, 53 => 0x19220200000c9320800000000009080800000000000200000001922000000012038828000000007080800005250c2010000000000018000000000003c0000000050800000000012101
  | 8, 0 => 0x212214000000041440c0000000000008000000000000000000001c20800000000000040000000000020000000000004000000000000e000000040440400000000000200000000c91030000000000008000000021442800000000908200000000000010000000202208000000003842800000000000000000000c51000000000000014000000000000c0000000408820000000000003000000021a2060000000000010000000000000000000000000300000001922020000000028400000000000006000000000000a
  | 8, 1 => 0x2000000000000c000000042880800000000000000000002122020000000404428000000040880000000000000000000000000080000000204428000000000002000000000e10a0000000000008000000020440400000008488200000000000030000000014214000000003840c000000007080800000000000a00000000000180000000000040000000042882000000010110400000001922000000000000004000000000004800000000000100000000000080000000000004000000020885000000000610a
  | 8, 2 => 0x4214000000043440c00000000000080000000000040000000000004000000043440400000000000500000000000040000000000002000000000000c00000000000080000000c510a000000021a208000000000001000000000000600000000061030000000024202000000001840400000000000000000000000040000000000000000000043442800000000000480000000851010000000082208000000043042800000006288080000000000010000000004208000000020440c0000000010808000000000003
  | 8, 3 => 0x20000000000010000000000001800000000000400000001022080000000304410000000000005000000000000000000000242140000000000004000000009082000000000000100000000142080000000000010000000000000800000004110a0000000000002000000000000400000000000000000000c9103000000020a2140000000304428000000062885000000000a10100000000142060000000314410000000000005000000000000a0000000024202000000020441000000000000200000000c1104
  | 8, 4 => 0x8000000020442800000000908500000000c110100000000000060000000430410000000000001800000000000a0000000000000000000002840c000000000000800000000e104000000000001600000000000000000000030820000000000004000000021220600000000000280000000000000000000012104000000002420600000000000040000000868808000000000004000000000001400000000000000000000428820000000000006000000000000600000000484280000000000018000000002100
  | 8, 5 => 0x82214000000042440c000000000005800000000000100000000000140000000404410000000000002000000000000300000000242140000000430404000000000002000000000000300000000000080000000038400000000020885000000000000400000000000080000000414428000000000000800000000e10100000000000020000000000010000000000000800000000000a00000000000140000000000010000000000005000000000000a000000000421400000000000280000000000018000000012103
  | 8, 6 => 0x1c202000000021442800000008088080000000c110a000000010a208000000000000400000000000180000000000090000000000008000000000000c000000086085000000000000a000000000000800000000000100000000000020000000000003000000001c214000000000000c00000000908180000000000010000000024202000000030440400000000000200000000000010000000024208000000000000c0000000428808000000000001000000000001000000000000100000000000050000000000004
  | 8, 7 => 0x1c2020000000204428000000007082000000010c10400000001922060000000048404000000086882000000010d10300000001902000000000000010000000000007800000000a1000000000004202000000042441000000000000080000000811030000000000008000000043040c000000000000000000000e104000000001c206000000003840c000000042882000000010d1040000000192206000000000001000000004088500000000811040000000182208000000021440c00000000000500000000c9104
  | 8, 8 => 0x3244100000000000008000000000004000000000c208000000003840400000006088180000000c11010000000000000000000000000400000000000200000000c91040000000000008000000021440c000000000000800000000000c0000000000014000000043040c00000000708180000001091030000000000002000000000000400000008608180000000021040000000218202000000000001000000000108500000000000040000000218208000000003840c000000082882000000000e10a
  | 8, 9 => 0x6000000000000c00000000000080000000061040000000024206000000000000c0000000090808000000012104000000021a208000000000000800000000000780000000121040000000000006000000000000800000000000080000000c510a00000001822080000000000028000000007080000000010d104000000001c208000000042440c000000000000800000010110300000002022020000000048410000000000002000000000000a00000002122080000000000028000000000000000000000e104
  | 8, 10 => 0x3c0000000000000000000000002000000021820800000000384100000000070850000000000001000000000000200000000000200000000090818000000000008000000000000200000000484100000000208800000000000003000000000000200000000000000000000000060000000000004000000000000600000000000100000000000048000000081101000000000000800000000000040000000000008000000101104
  | 9, 0 => 0x1800000000000100000000000080000000000000000000000002000000000000a000000000000800000000000040000000000020000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 6 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 7 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 8 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 9 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 10 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 11 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 12 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 13 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 14 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 15 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 16 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 17 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 174 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 174 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 591 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 576 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 591 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 735 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 735 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 195 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 195 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18446744069414121472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_111639__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_111639__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282366920938439722414984296975564800 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340282366841701762928955985374343655424 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18446744069414121472 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_111639__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_111639__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 10
    ⟨fun i => (33 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (12 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_111639__k12_aux
theorem PEqualNP.Outside.V_meta_111639__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439722414984296975564800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439722414984296975564800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_111639__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_111639__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
