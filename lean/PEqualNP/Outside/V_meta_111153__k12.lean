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

namespace PEqualNP.Outside.V_meta_111153__k12_aux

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

end PEqualNP.Outside.V_meta_111153__k12_aux

namespace PEqualNP.Outside.V_meta_111153__k12_aux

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

end PEqualNP.Outside.V_meta_111153__k12_aux

namespace PEqualNP.Outside.V_meta_111153__k12_aux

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

end PEqualNP.Outside.V_meta_111153__k12_aux

namespace PEqualNP.Outside.V_meta_111153__k12_aux.PermInputs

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

end PEqualNP.Outside.V_meta_111153__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_111153__k12_aux.TableSearch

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

end PEqualNP.Outside.V_meta_111153__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_111153__k12_aux.BaseMask_aux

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

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfcfcc000fcfcc000fcfcc000fcfcc000fcfcc000fcfcc000fcfcc000fcfcc000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xffeeffeeaa00aa00ffeeffeeaa00aa00ffeeffeeaa00aa00ffeeffeeaa00aa00
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfffcfffcc000c000fffcfffcc000c000fffcfffcc000c000fffcfffcc000c000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfffffcfcfcfc0000fffffcfcfcfc0000fffffcfcfcfc0000fffffcfcfcfc0000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xfffafffaaa00aa00fffafffaaa00aa00fffafffaaa00aa00fffafffaaa00aa00
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffffeeeecccc0000ffffeeeecccc0000ffffeeeecccc0000ffffeeeecccc0000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffffafaf0f00000fffffafaf0f00000fffffafaf0f00000fffffafaf0f00000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffffffaaaa00aa00ffffffaaaa00aa00ffffffaaaa00aa00ffffffaaaa00aa00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffffffcccccc0000ffffffcccccc0000ffffffcccccc0000ffffffcccccc0000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff0f0f00000fffffff0f0f00000fffffff0f0f00000fffffff0f0f00000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfefcea00fefcea00fefcea00fefcea00fefcea00fefcea00fefcea00fefcea00
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfffefffeea00ea00fffefffeea00ea00fffefffeea00ea00fffefffeea00ea00
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfffffefefcfc0000fffffefefcfc0000fffffefefcfc0000fffffefefcfc0000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffffeeeeccaa00ffffffeeeeccaa00ffffffeeeeccaa00ffffffeeeeccaa00
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffffcfcfcc000fffffffcfcfcc000fffffffcfcfcc000fffffffcfcfcc000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffffffafaf0aa00fffffffafaf0aa00fffffffafaf0aa00fffffffafaf0aa00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffffefefcea00fffffffefefcea00fffffffefefcea00fffffffefefcea00
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_41
def pairsG : List (Nat × Nat) := [(1, 9), (1, 33), (8, 9), (8, 40), (32, 33), (32, 40)]
def r1sG : List Nat := [1, 1, 8, 8, 32, 32]
def r2sG : List Nat := [9, 33, 9, 40, 33, 40]
def mpG : Nat := 0x3f
def pool6G : List Nat := [8800927490313]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_41 == dom_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

def isoMv_50 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41

def isoMv_52 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41

namespace S_30
def pairsG : List (Nat × Nat) := [(2, 18), (4, 20), (6, 14), (6, 22), (10, 14), (10, 26), (12, 14), (12, 28), (16, 18), (16, 20), (24, 26), (24, 28)]
def r1sG : List Nat := [2, 4, 6, 6, 10, 10, 12, 12, 16, 16, 24, 24]
def r2sG : List Nat := [18, 20, 14, 22, 14, 26, 14, 28, 18, 20, 26, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [26431430988818, 26414217564692]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00cf00ce03d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfabcf4ade57d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 32, 34)] (by decide +kernel) (by decide +kernel) low_41

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 34), (4, 36), (6, 14), (6, 38), (8, 40), (10, 14), (10, 42), (12, 14), (12, 44), (32, 34), (32, 36), (32, 40)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 12, 12, 32, 32, 32]
def r2sG : List Nat := [34, 36, 14, 38, 40, 14, 42, 14, 44, 34, 36, 40]
def mpG : Nat := 0xfff
def pool6G : List Nat := [35210344145954]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000154000001540282800002828444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 16, 18)] (by decide +kernel) (by decide +kernel) low_52

def isoMv_45 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_iso isoMv_45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_51 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_53 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_57 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_58 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_60 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_30

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 9), (1, 33), (2, 34), (3, 11), (3, 35), (4, 36), (5, 13), (5, 37), (6, 14), (6, 38), (7, 15), (7, 39), (8, 9), (8, 40), (10, 11), (10, 14), (10, 42), (12, 13), (12, 14), (12, 44), (32, 33), (32, 34), (32, 36), (32, 40)]
def r1sG : List Nat := [1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 10, 10, 10, 12, 12, 12, 32, 32, 32, 32]
def r2sG : List Nat := [9, 33, 34, 11, 35, 36, 13, 37, 14, 38, 15, 39, 9, 40, 11, 14, 42, 13, 14, 44, 33, 34, 36, 40]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [35236080394788, 35227441367336, 35214639114274, 11025720550414, 35214640548129, 13237628445198, 35214606862625, 35227524015138, 13224743805454]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 4
  | 5 => 18
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb5031328b07b5dcd2eb9cc12024c6ddb
  | 5, 0 => 0xe14790c3ddfd62dfd975ad84c3e012bca835d8cba3ae23707c1ba1ea7764c7f86093da4a5c0c24ef515859404f8b765b4617139e28fe8838231f330a1e84921819fcdcbd125d1ec2
  | 6, 0 => 0xe9475e4dddfd62dfd975ad84a7be4e76a2db35a48151f4be7f3856a27bde9db26bca2ef067219c705b081aa83c08d0233b576e79058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00eeee0000eeee050500000505ffff0000ff00ffaa0000aaaaf0f00000f0f0cccc0000cccc
  | 0, 1 => 0x555500005555fff00000f0f0ffff0000aaaaaaaa0000aaaa33330000333300ff000000fffafa0000fafa00000000ffff
  | 0, 2 => 0xffaa0000ffaaffcc0000ffccffff0000f0f0ff00000000000f0f00000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3a4aa4324a84398a44188204
  | 5, 0, 0 => 0x3040c429c460814e103d4a6081e850818a429cc06114e12b14a6095885398ac829cc90954e60bd6a77180c569cc12a9c2c5a94c162d0a0399254
  | 5, 0, 1 => 0x710818a70818a5
  | 6, 0, 0 => 0x673040c601c20629406081885398206298e68840c6398250318e608188601cc162d5a73040c63d0c10318073240c53ccc10318073040c501cc103d6473040c6
  | 7, 0, 0 => 0x73040c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000000ff00001cfdff1f004fff000000cdb0e0fe001cf1c
  | 0, 1 => 0xfff3240e0fe0f00cdb000cdbfe30e3f00fff0e0ffb0fffff
  | 0, 2 => 0xffcdb0fff1cfe0fe0000000f1f01f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf92ab68ff54937dfdfa12004ffffff9b7cdb4e8fe025cf1c
  | 0, 1 => 0xeda324cfafe0fb7eff125cdbda30e3700ab65edffb06d549
  | 0, 2 => 0x9ffddbafff5dffaff6892000b1701f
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
  | 5, 0 => 0xdd9e9213d4683e24bc9aaea5823f9d0e7fec20777bde9db278fd1a2066b9fe155b081aa84cf6d8ee465951473b576e7936a483ef2f9f757d25409094137fdc2e0f49110e058fe465
  | 6, 0 => 0xec19ac9ce2354b11d0d157b6cb56f5062c66de4114f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8611001c
  | 6, 0 => 0x20d05
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 3 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 32, 33)] (by decide +kernel) (by decide +kernel) low_54

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 9), (1, 33), (2, 18), (2, 34), (3, 11), (3, 19), (3, 35), (8, 9), (8, 40), (10, 11), (10, 26), (10, 42), (16, 18), (16, 48), (17, 19), (17, 25), (17, 49), (24, 25), (24, 26), (24, 56), (32, 33), (32, 34), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 1, 2, 2, 3, 3, 3, 8, 8, 10, 10, 10, 16, 16, 17, 17, 17, 24, 24, 24, 32, 32, 32, 32]
def r2sG : List Nat := [9, 33, 18, 34, 11, 19, 35, 9, 40, 11, 26, 42, 18, 48, 19, 25, 49, 25, 26, 56, 33, 34, 40, 48]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [35287738681640, 35257439031856, 18705122599442, 35227374258472, 35257791809825, 35227610122536]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 3
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6ecbae432f4793971c2b91e0
  | 6, 0 => 0x6ecbae435bafac8c4638bc03104786800f0260ba0d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0ac0c0c0c0c0c0c0c00000000f0f0f0ff0f0f0f00000000f0f00000f0f0000f000f000f000f00505050505050505303030303030303
  | 0, 1 => 0xf0f0f0f0f0f0000e0e0e0e0e0e0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x326755326155432105
  | 6, 0, 0 => 0x32675504327054326756943267604326754328676
  | 7, 0, 0 => 0x432675
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c073000e7c0ffffff000000ff0000e0f80fe3f8cfff183
  | 0, 1 => 0xfff00001ce7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x13c2f3245e7c06d6b5f9294a8ff4244e8f91ec3d0cdba183
  | 0, 1 => 0xfffd6e37deff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 5 => 6
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x641c84cb5bafac8c49a5ccad31a80ded0f0260ba03876782
  | 6, 0 => 0xa967b50977130625638b81de43cbfcf33d562263
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc40b
  | 6, 0 => 0x70c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 4 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 18), (2, 34), (4, 20), (4, 36), (6, 14), (6, 22), (6, 38), (8, 40), (10, 14), (10, 26), (10, 42), (12, 14), (12, 28), (12, 44), (16, 18), (16, 20), (16, 48), (24, 26), (24, 28), (24, 56), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [2, 2, 4, 4, 6, 6, 6, 8, 10, 10, 10, 12, 12, 12, 16, 16, 16, 24, 24, 24, 32, 32, 32, 32]
def r2sG : List Nat := [18, 34, 20, 36, 14, 22, 38, 40, 14, 26, 42, 14, 28, 44, 18, 20, 48, 26, 28, 56, 34, 36, 40, 48]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [26439987368468, 35236013285928, 35227423351336, 26414251119634, 13237493174798, 26414588896276, 35210344145954, 26414217564692, 26414588895762]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 10
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xde404546d94b184fc633042693787a544a70dfc03b0dd74535eac7a031c95a621bd7c32c17b655ee
  | 6, 0 => 0xd1229a47b88e7d9fb0c2758f9e7b792b89f5610b85d3f3cd7d2307bf3ee011901a3d9d911a38d8140c99170a01faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaab5555540155555402aaa80002aaa80005555555500000000aa00aa00aa00aa0141414141414141408888888888888888000555500005555
  | 0, 1 => 0xa8a8a8a8a8a8a8a95555414155554142aaaaaaaa22222225555555555550000000000aa000000aa0154015401540154282828282828282c444444444444444
  | 0, 2 => 0x5555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1843090a42890b52890a3a90485014a3104ea428c295314483a8c4801d4862882a4188205
  | 6, 0, 0 => 0x218a3121805189075810a312180428c415010c5121404189005610a31218851bc486010a242948e28c486010a31215a428c486
  | 7, 0, 0 => 0x428c485
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff0fff800fc000f000000e3f8000387cfff88cf03fff
  | 0, 1 => 0x3f7f0ff87cf00773ffc000f0007ff1c07fffc783000773
  | 0, 2 => 0xfe3f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6db35cfffb58fd225f924ca4e3f9024b97cedb08c702dda
  | 0, 1 => 0x36ff7faffb7dfb6ffbfff6ef30004ab1c06fdb4683124f73
  | 0, 2 => 0xff3fda
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 17
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe276f2b0e1a99461c492eaf1b9244aadb88e7d9fb4e09519b26930b2ac1fffb29ec973069e7b792b915cd87789f5610b85d3f3cd4c93db9b1a3d9d910c99170a03303dce
  | 6, 0 => 0xef945754e96adfeaa4e5cfaca21300478159b529616ad6cd5f32b75e4a8681084a759e842957f7c720b8053b12ad2285
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x44409921220a
  | 6, 0 => 0x362031445
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 3 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 5 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 6 => checkCutEntry dom_50 roots_50 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 9), (1, 33), (2, 18), (2, 34), (3, 11), (3, 19), (3, 35), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 9), (8, 40), (10, 11), (10, 14), (10, 26), (10, 42), (12, 13), (12, 14), (12, 28), (12, 44), (16, 18), (16, 20), (16, 48), (17, 19), (17, 21), (17, 25), (17, 49), (24, 25), (24, 26), (24, 28), (24, 56), (32, 33), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 10, 10, 10, 10, 12, 12, 12, 12, 16, 16, 16, 17, 17, 17, 17, 24, 24, 24, 24, 32, 32, 32, 32, 32]
def r2sG : List Nat := [9, 33, 18, 34, 11, 19, 35, 20, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 9, 40, 11, 14, 26, 42, 13, 14, 28, 44, 18, 20, 48, 19, 21, 25, 49, 25, 26, 28, 56, 33, 34, 36, 40, 48]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [26431430988818, 35287738681640, 35214605558308, 13224490699022, 35257506141232, 35214640548129, 18722302469140, 13237628445198, 35227440128552, 26418512531988, 35227727041058, 11008540680457, 13237493174798, 35236030063144, 35287621308976, 35257792334113, 26418546086930, 11025720550414, 18743405974036, 35214606862625, 18722302468626, 13224743805198, 35214724239906, 35227610122536, 35214607255841, 11025720549646, 35236080394788, 18704784823314, 26431431904786, 26431430988809, 18721964696594, 13237628445193, 26439987628308, 26439987368457, 26439987366164, 35257506206256, 35227524015138, 35227441367336, 26461833011465]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 61
  | 6 => 298
  | 7 => 801
  | 8 => 280
  | 9 => 20
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf6fa0d0ff6422837d994e346d78b04e9d4fa5172c590715ac4cf2e0ac4351af1bcde464bba346190b5a5c2a9ade806b7acbb7e51ab164547a57df7a395895efd9254a12a919a33678ef6110289d88b9088c1676382f80a3e7e87e5107aea2a7a782c6f70723020ed70b2cdda6b21684269f1f04963eba40761bf44b9613141b759754c22558b860e55239c994e49eb714b137eec4a5d7c0d4a009a6b4943f56a43fbae783cecf5cd30effa7330276e192937bbaa2734717825448b2a1f3fa6b21e29e2941a73ea53169b8c9a1448fc45109b5fc7103c11200e1a1e8107ede7d103986d11013a6be800df2f26008af5d900888364
  | 6, 0 => 0x291fc79126df4027259f769a24fd28ce24bccb4d24769aac22232f2422139a6421a142472195a08c207dba231fcfde7e1f581d991f52c00d1e3308ee1db7f4151cef32921c22868e1c19efbe1ba8bbfe1b70e3a418e378db18e3578117ace86d1723f9b61625a4bd15883996150b71d4149a035312faf3b412e36a6512d5f09712ca7e8c11274d231100321e10f67c0110d1afae10a224c80efd143c0e1d7cab0ddf43230d42ab920d227c4c0bdbe5120bc737ec0aa1e3fc0a630f4d0a59516109d5ab84087ab52b07fe3fd307e8a2d7077a4967064e55dd06071a8105b823ad0523b6cb051ef7b804ab5bb5046eaa6e0349bb5e025d0df701f2c3510084af71
  | 6, 1 => 0x4b7a5d6a49c80e964925c638491085fc48ca513e482840474819e03d47bde16146854d2c466c5015462b866c4599cd8d450b2a4043d81ead438086bb42832e5f417991b340b9225c3f3bced23ee7fb913ecaf5d43eca1b843d6089e83d09a9933d02b2693cd8d6743ca9f1eb3c78bf833c0162cc3bc21c1a3b73fcfe3a3c85f83925fe3a38c63c4837dd177a379a7acf376c5edf37604fb836c7714035038bc634b3636f3438be2532fc7e7c32dbf56032bd4a7f32a284ca3165d130313b8def3051970d2ff741c62fbcdc0e2f47e8512daaeabe2da2fb2e2d89142d2cdd2f582cb3dc772cae2f452bf9abf82b9106e22b65c8c32ad870cc2a39884f29711cf9
  | 6, 2 => 0x7b3832d67ae0a11d7ad6478a7a6f5a907a084709794d526078b87b24785b0b1777f59e9877c72736777a01e4770d4b337576c4be7273714271eb314e711bc9cf7094f36d6f0ff2d06e6707666c8325366c56b28e6b8293ac6b7aa41c6b602ccb6a0d4c9969ec4ec1691a935468cb8bcd6817e3086642b1ba6610b0bb64b6682262d8cb5d6286edd261fc89f761ecc5a4602e80765f6d3d265f3c4d2a5f10a6005ed32a0d5d58aca15cd31a215c4f34145bf99e595a1567d95941dae358ac77a957b0af525747a9a05738c8965737fc8654990dc15488f0e5545ba0d753baaf145306af2e51afdf3c4f08ba5b4debc70e4d7087394c95892d4c856c514ba9d394
  | 6, 3 => 0xbca4545abb2f789bba346190b9ddb5ceb93fc994b75e6be4b724fb4eb64676bbb5da9890b2a22d6db244fabcb1848b65b0b3eb96b092519ea9d951eaa9a532eba98398f3a79a165ca70dbd68a655fa48a5161f87a326de73a2011805a11d0016a0d7918aa03899619f9e76dc9d8266819d5c2ec59d13f6189c769c849b9687a79ac177dd9aa49e809a88a6469a5580c69620cdb996053d6d933f6f10932815ae92cd6817923349c591db2e5091a3e77c90e037538d01677a8c46b2778c03eafa8b24911a8aa74f0f886b969f87d1b6a28740cb318706aa2e868758aa856a29a68531fa26833bb76a805c0b0b7d8764d97ca1c9567bd61e6a7bcbd9547b4713e0
  | 6, 4 => 0xfff89b43f79d8584f6422837f548701df524d58ef08112b3ee3f3b12ed2150faed00c7dee8c56f10e74c990fe64179c1e5b82081e5318954e491b2f9e36cfcbae3311f07e24eeb9de0a44614dff51ae1de99bd94d78b04e9d5581ed6d15950bbd0ffbe9ccf8817c4cb732ebaca1a7e91c91c2e00c91589c7c89da181c85c5639c7474ecac743236cc689107ac5b0dce4c47d4687c3ca57bdc28d2786bf8eb4d8bf287fe2bdac0c55
  | 7, 0 => 0xdb0d3410d7fcf030d705e4c0d6a41550d4c96070d4b6ee40d3f6cda0cfdf2310cf96de80cdf040e0cd48c5c0c5be1980c3025590b87a54f0ae4e73e0ab113b20a9cd3050a36433509baeccb097f4255097e4be1095586ce090b2c3008cdc9ff08c04d1d088f8c2f086df8bb08198c9907d5316f07cb813407c9396c078855410740f978073325e006d1977a06c2ea0306be7c2e06a471e506a21a960688b2d30620bd3c05eabb9705b2eac5056af0ba0560aa72050cdc2205079cff04fa6d9d04f5e9540484aa6f0474d6a103fe5f78023e56a5020a349501c7d16f01c7bd4b0196e9b5016f12a7015f4010015ba7ab00bcc889009978f5007e6b5700242408
  | 7, 1 => 0x18b26e221892709818917f9418889a7a181b6ec818086f5217fc1a5217f4260017ebe64817e67a9117e17fa41702826616c0d6f2168f70151635ced61601e6a615ebf2fa15d9e63015613a26154ef378154ed0c3150c589714eee25d14a50009149a4ea1148f3e3a147c1fb2138b29e31357233a13543bcb133bd65512d6319e128412671227f09d1183b7ed1182c6e911500d461105c7e310fdcf4610b47c7510b1aed2109cdc0a108dfb00108d2ef01082e40b105cb2960fe2f5fd0fcf05c80fbd81990f7aa6bc0f5e8c8c0f5d5bef0f4d50c40f27162b0f250b2c0eeac9300ed51c0e0e7e84800e5684bd0e41de8b0df46e470dee402b0de050250dcf85ae
  | 7, 2 => 0x292d555f28ff385328f04e5128da21d62865253a282ec36b27d9266427bc39d027b43dd427a28a292792229926c8b8692693144426723f67265099e325e12f41258b9986256ad9fc24a4de90246a0b8a241a19e723efb98523b0b5072308cf9f22e36ade22b12ef0226fc5be2267088322272e9b220099e721da66e82185dc372176a61621701c68214525f5213b82992118d8ca202d9691202b40b21facd7a31fa102d01f415ead1e93cd9d1e4d154f1e3cc8831e1b2e8b1e0b9a8c1df5c4f81de93ccb1d64beba1cf266f11c90119b1c6686f61bdc203c1b5aa7ce1a9516701a87c2501a0a201f19d6e25419729319196c97d4196939d2191c880718c03d90
  | 7, 3 => 0x36c90eb0364f86a93622fc1e35db239335ccf2f83532e67c350e8d4334f2ac5c34ea9d8534c730bd34824e4b345d49fb340f7ca4338c9ad2338b1457333fecef32ac8e8132a284ca328aacd03247800a316f288b312262403119d491311656bb30fab30230f40e0b30f12200309c69a1306caa7b303adb3b303247ff300c4a222fd4ace72fa60ebd2f0a94012e5ab8872e5969022e1f778a2df7aa6c2ddbe4da2dba570b2d958b512d727c8c2d4ca52a2d1928f62d0b08af2c8cd9122c002f4b2b8e85242b8962062b7e36a02b170a3d2b0c54332b0af04f2ae6ef722a81d2442a71ab6e2a4db51f2a2ff0702a20277c29e31ab929c07ba3293af780292ec3ba
  | 7, 4 => 0x48f220d548eaf0004887d5014879a973486b9cc5481bd5564819470e478a6e5d473a6d92472dfb7b471c35eb46c830654697f60b46346683463352ca45bd00e6459be4e1458bc1a6455dd48144d5ebfc447f5f9c4479c38444656a0c4421a80f43ff470e43f8662a43dc1dad439a4236435dbaea42f9159c42e4851041eec1fc418799c540d524be408d4406400d5dbe3fe1dd833fbe87003f4a96ab3f47e1393f36e8fe3efb5abd3ec683df3ebf5c103e2a98cc3dbce0d53d71fd593d3c97f43ce213743c7bdb083c59c13f3c026b2a3bfbc27a3aaffb383a8e31643a57310839f7320a38f7929f3889bf72381d549c3809d1e037bd2922371be0213705812c
  | 7, 5 => 0x564dfa16562ee5515629f4855539a68b550243ad54d4e52b54b9eeba5478803b5431b23f542a9fec540efd8e53ddd8b0536d4d2652f219fd5281bc6d5271f78f520b52db51ccfdab51c24eaa511914bb50f4e59f506f731950039fe04ffb3acc4ff54ae64fcdfcf24fb3e0ad4f968dac4f961a4d4f94cfd04f780cbc4f5b60db4f5a6fd74eaa869d4de363084de119ad4dbdc7b54dab360f4d96a5834d7df7ce4d19e5974d0e53624cc3be474cc0f5cc4cc021bd4cacc4fc4c7d48184c36b62c4c2e2dab4c229a814bd65d2f4b72ec144b3060ba4b2026574afc9a304aee95694a93fdf64a07ce474a058ddf49ee26674910e1cf490b118a4906e25f4904d469
  | 7, 6 => 0x6a161b4269cae70769bc6b2669548d24691e016968b75ff2689eda7668832f496722c01366c0728d664606fd65b4cf4a65a37f6d659de7b6652e1b4b652bc5bd64b6aefc6493563e6453730a636291676319f45762fa655562d8cb5d62cc084362bc2e5c62b0a6076245d47961c7627361546abb6088d7de601407685ef7b5895e6b51f15e46b5315e2d20ca5e053f7f5dfc82eb5df3faaf5d97f1e35d6766b05cd1d3785c8704475c7c04cf5bc6de3d5bb9c0fe5b6d297d5b5788ea5b0429155aca5d735ab8a9c85a79a54a5a757c235a7232805a5b59785a2e99a55a2cc3f459adaf2658c718515827cd6658039e4a578a7e97573979b55737fc8656cabf7a
  | 7, 7 => 0x7e5eb0787e0956ae7d6f894a7d4a419d7d197eef7cfc430d7cf70da37c85f1297c34289a7c14ddb87bd6da417ba3efb57b9edc3f7b62a7bf7a98c0657a45e6c37a390bfb79d94eb879c81d307971736576f54e9076c3c046768b9554765f42f57588598474f972b174d9759b7480d247737e297e7371dd96734e5474734c9f7673372e187322a3cc72b04c037223dad171faf0d171d3a0287162bd45700eb7ac6fd038096fc727d96f4576b16eac0e176e550da16e0cd92a6e09f0ed6deaba066d567dbe6d043ea96ca5bfe46c6b07056c62595d6c3ef1636c30dafa6bf75fd76b7aa4ea6b6f4ef26b5255246b50b1166b3af8516ac4e77d6a698cb76a6356dd
  | 7, 8 => 0x9144f6149103db5190e037538f6e663d8f42d8118ef363738ef0bda98ecc8e8d8e9106df8e902fad8e8d21e18e6302838e5910f58e46ca478e29d7d78d145d498cbb13f68ca1dd548c8d4e388c50b5e88c3afb688b90331e8b82defd8aaa1a038a7a9db889bf680789bedb5e89ae061d88e7509e88dd4a2e88d4431e888b0dc68856635b88174f5987ae63808738119c8700b65a864345b3862d03eb85d6dadd84ffc7a18394a9d4838cae8a836fb0fb8369a80982b2a86082b0af5c82a3113882944ec1827719248232e66481c08e9b816d22cc8167be34813346f98111636880c69aef809c8134803b48607fea41f47f6c93bd7f348d087ebc7b127e62c789
  | 7, 9 => 0xa9801ee4a946f7e0a8d0e661a89c906ba82bb8c1a82101fba8062184a7e6b62da73369e3a69080a9a6768364a655fa48a5ef34eaa543a8c3a4e92ca5a4b7b929a4b004d2a4428a2da4151595a3f6f2dea1987d1aa11d0016a0a58af5a093d74aa06bbb559debb0569daa7bcd9d70dda59d4e037f9cf995a19ce83a339ce646e89cc2af719ca75a479ba41e079ab8455a9a8cdd559a399e549994f88699487aa89944d26b99357d91991a12f198b9ce0b98a206619785ee34977147d69752bd69974a5a3996f4423d96d01321965c958995e626af959d340c950529e794f6110d949a11839458a618940820c793a98caf923b94a0923619c091ecb7d991b18ab1
  | 7, 10 => 0xc7bad76cc79e44c6c76ab8eac751eb93c722d832c71e4066c6d9a3e1c6af14d6c69e7be3c62a8d91c50fba8ac4f17c22c4a34fb4c47ed87dc45b15b3c2f55ff7c240546fc1438dfbbf1f539ebeab9042bc9fcb20bc3f2f60bc1d4022bbc0f779bbb9ddd8bb9f5d81ba2cb096b9125b9ab90c32fdb905c68eb8b4c543b8852f28b8110090b80431b8b7da53abb6f1867ab6468ad3b5df2d63b556e661b52bb7ccb40748eeb3c5e788b3aebd22b2f7640cb244fabcb21b0712b18896bbb1498684b13f7f39b10ed706af4a1baeae7c8ff5ae7a07f8ae16ce58ad4fc582ad0bd023ad09eef0acfef7e7acb391a9ab78be69aab8de38aa994c0aaa61b361a987160e
  | 7, 11 => 0xea8b3a97ea0fb550e9a6c977e961d9abe9435bdae8538ae5e75621b1e715a04de7001d28e6f82d98e6eba6c8e6d3c175e678ec1be6341ff9e53126b1e27552aee24fb7e4e1e6cc0be16004fedfd4239adf38302cdef4a904de9849e3de3eec65de25f21adc8e32f7dc56894adb3dab48d984ba31d9195082d8df48fdd8114742d809fbf4d8006828d7dd9946d734ab98d6827ea1d5220327d4f171c4d4e3be7bd4138bfad35f5289d3598fafd2b65212d271ba71d23889ebd0b92cb0d008a737cf73c5f6ce8368cace4058d3cd3fd826cd2585cccd197cd1ccce8c07ccc52a17cc67d89bcc5e9a47cc03e04ccb84be7ecb145b91c9f3d846c88bdcdec85246a6
  | 7, 12 => 0xff640b3dff3d1588fe9586f3fe24198cfd76da79fd676c26fa8a4467fa5d4e62f8dbc959f8d9e37ef7f54a0af7813a1af6b5bc52f545a6acf4b303e2f4081177f3b54d48f3a28d70f38d6f6cf2b77ab3f1195156f0ccf46deff24528ef7db586ef502352ef335fc1ef1f5033ee58be30ee2ae944edf34286eb535dafeb412c1eea90c059
  | 8, 0 => 0x24f1d90e24c639ab24c4815c241a19e723bebf212331811321f40ce02085ba6f1da0f8bb1d3ebfa81d291e511d0c61251c3bd1d81c1a73291c1160c61c02e4e51b9b06e31ae5543519959b0d196939d218ed5c08180f157b179ba5681723715416ed244d1512820214c25be7141f8fdd140ddc3213b478a211b6e00f117fcfcb1106cdc710dfc44d10af5719108d2ef0108a262d10739a890ecd7e060e9187990de1f81f0db3a33c0d4c5b2b0cd4669f0cc27f900af1fed60a9f6c030a6e47250a4a180909d69a7107f0d0240700687906940e55052b8f9904be9b5d0451cc9a0402104d03e57276025a06d301dd076b01c0cf2f019bcd0d01737d8800f26ece
  | 8, 1 => 0x4b8b4c2a48a30f4847e56217479295b94716cec646d9577144aae8624433319843cfd02243cb072843a4cbbe436b49e541e4c453414c634940f62fdf409f8ab4408d44063fd89f2f3d41059b3cc117773c05e1c63bcc4b8e3a9cdd1a3a4a87f93a2919be3a1aa6c23889bf72387f886f382614fb381d549c36fa74a836aa157735db239335895b04352b3a5934f9221f34bd92e333dbc03533c0c90033ac49493357dd2732c6a5cf3265f79931c32ec3315f0dca30a941483069bd2d30452eee2f1583e82dbb214e2cc710002c9d909e2c8c60822c8995d12b3beed92b384c9529ac83962900b4f728a5bcb4273fec7026dddbc7259565192547379b25029ba3
  | 8, 2 => 0x881c49d687052ecb861b4d85861a5c8185b3ccb18513d73f84fccbd183490ab0824f20f681a2fbbd816c4ed8810644fc8077f719807372d0801c3ae380067e947db0481d7d57e2b57c3a52057a98c0657a076bf27937382478e4f5a276374ac7752fd48173a4843a7278be2071e3fb2170227bd66f36b6b86f1f7e7a6f0e63416ea16f056e05b5cd6d6ed5cb6cd46e566c96dad26bf2d3266bee9c076afb3f026a75398c6a04d46d6716b4736608c41363e033f75bcd8fcd5a7232805a0f56b156c7b29456a65876563d6c9d555e780a5514da2a53fb90b353ebb6ee538ed0be52b23514526f455b509f8ca34def43ed4cfebf194cae6cf64c8d80f44bba9700
  | 8, 3 => 0xd676da41d5f72ec6d35f5289d271ba71cff609b7cdef810bcb41d630cad8ea57cad7f953ca1e5d15c87c4895c82a4e78c708d5a6c52d073fc2d474bfc2157f87c088584ac026c9e4bfb0bb14be620e8cbd880469bb5f66ffba11faf3b8b93da7b7f96484b7eab95db7794bf6b40748eeb3c7f7b0b399a266b158ad0fb14a7c74b0b06ff8af0a244eae08364cad7136f2ac584a90a8aceb64a888922ba3bd12ada0c6aa129e86591b9e60f45a9de491ff9bca851899661cd897e4107297941ecf966087349595db7995546bd094ffe11f9492ddb29150519690dec3a2906c6bd98ea1b5b78e3118c78d8425078d452c7b8d29a2818c0b847c895dd9a188c8f860
  | 8, 4 => 0xfffdfc59ff0a3806fee73185fd76da79fbd97b37fbcfa734fab21684f8efc2edf87f3071f879cc89f8037aa5f61649e1f0715766eeca28f2ee9a4055ee12c54dec01c0ebebeba476e3412cc1e010dfbadf5c7d15dc06615ad982c8fbd963f390
  | 9, 0 => 0xf92dd199f61649e1ee12c54dc708d5a6bc1d1430b749d50ab40748eeb158ad0fb03b1c5fa42346308f8b65ae77cbd18269904ec95d017f5146d957713ef2c9303e51fe3b3ba45360358f846f242a74e0
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccffccccccccccaaaaaaaaaaaaaaaa000000ff0000ffffffffffffff00ff00f0f0f0f0f0f0f0f0cccccccccccccccc00550055555555550000ffff0000ffff
  | 0, 1 => 0xff00ffffff0000ffff0000fffffff0ffff00003333333333333333fffffffff0f0f0f0ff00ff00ff00ff000000000f0000ffffff00ff0000ff00ff
  | 0, 2 => 0xfff0fff0faf0faf0ffffffffcccccccc000011110000ffffaaaaaaaaaa00aa00ffffffffaaaaaaaaffeeffeeff00ff000f0f0f0f0f0f0f0fffaaffaaaaaaaaaa
  | 0, 3 => 0xffffffffffff0000ffffeeeecccccccc00ff00ff00ff00fffffffcfccccccccc000000000000ffffffffffff00000000ffffff00ffffff00ffffaaaaffffaaaa
  | 0, 4 => 0xfff0fff0fff0fff0fffffcfcffff00000000003333333333fffffff0f0f0f0f0fffffafaf0f0f0f0ffaaffaaaaffaaffffffffcccccccccc0055005555005500
  | 0, 5 => 0xffffff00ffff0000000000000f0f0f0ffffafffaaaaaaaaa0000000033333333ffffeeeeffff0000fff0fff0f0f0f0f0ffaaffaaaa00aa00ffffff00f0f0f000
  | 0, 6 => 0xaaaaaaaaaaffaaffffffffaaff00ff000000005500ff00ffffffffaaaaaaaaaafffafffaff00ff0000ff00ffff00ff00000005050f0f0f0f5555555555555555
  | 0, 7 => 0xfafafafafafafafaeeeeeeeeeeeeeeee00000000ffffffff0000000f0f0f0f0fffffaaaa00000000000f000f0f0f0f0fff00ff00aa00aa00fffffffffa00fa00
  | 0, 8 => 0xfcfcfcfc00000000ff00ff00000000000505050505050505ffff0000ffff0303ffccffcc00000000ccccccccccccccfffefefefeccccccccfcfcfcfcfcfcfcfc
  | 0, 9 => 0x1111333333330f0f0f0f0f0f0c0c5555555555505550ffffff00cccccc00ffccffccffccffccfffffafafffffafaffeeffeeccccccccffffccccffffcccc
  | 0, 10 => 0xfffff0f0fffff0f0ff00ff00fa00fa00ffffffccffff000003030303030303030f0f0f0f0f0f0f00fa00fa00fa00fa00ffffeeeeaaaaaaaaaaffaaeeaaffaaee
  | 0, 11 => 0xffccffcceecceeccffaaffaaffaaffaa0000000055555555ff00ff00f000f000fffffafaffff000000cc00cccccccccc00ff00ff00ee00eeffffffffeeeeeeee
  | 0, 12 => 0xee00ee00ee00ee00000300030f0f0f0fff00ff00ff000000fffffffffcfcfcfcffffffffee00ee005555555555005500ffaaffaa00000000fffcfffcfffcfffc
  | 0, 13 => 0xff000000ff00003333000033330000000f00ff00fffffff0f000000000fffcfffcf0f0f0f0ffffffaaffffaaaaffffffaaffffffaaffffff0000000000
  | 0, 14 => 0xfffffff0fffffff0fafafafa00000000ff00ff00ff05ff05ff00ff00ffffffff00000000ff00ff00eeeeeeee00000000ffff0000fcfc0000ff00aa00ff00aa00
  | 0, 15 => 0xcccccccccccccc00f0f0f0f0f0f0c0c0ffeeffeeffeeffeefefefefeaaaaaaaafffffcfcfffffcfc0101010133333333ff00ff00ee00ee00ffffffffffffff00
  | 1, 0 => 0xcccccccccccccfcf0033003333333333000000ff000055ff00ff0000ffff0000000000550000ffffffffffff00ff00ff00ff00ff00000000aaaaaaaaaaafaaaf
  | 1, 1 => 0x555555555555550000aa00aaaaaaaaaafffffffffff0fff0ffffeeeeffffeeee00ff00ffffffffff0003000300ff00ffaaffaaffaaffaaff00ff00aa00ff00aa
  | 1, 2 => 0x101010101010101fffcfffcfcfcfcfcffffffffff00aa000000ffff0000fcfcaaaaaaaaaaaaaaff0055005500550055aafeaafeaafeaafeffffffffffaaffaa
  | 1, 3 => 0xffff0000ffff3333ccccccccffffffffccccccccccffccffff000000ff00ff00fefefefefefefefeffffffffffffccccfffffff0ff00ff00ccffccffccffccff
  | 1, 4 => 0xfefefefef0f0f0f0ffffff00ffffaa00ffffffffff00f000aaaaaaaaffffffff00ff00f000ff00f000000f0f00000f0fffff0000fffffffff0fff0fff0f0f0f0
  | 1, 5 => 0xfffffffffffcfffc00000000000000ffffffffffffccffccffffffffffeeffeefffafffaf0f0f0f0fffffffffffff0f01111111111111111ffeeffeeaaaaaaaa
  | 1, 6 => 0xfffcfffcff00ff00ff00cc00ff00cc00ff00ff00cc00cc0000fc00fc00fc00fcffff0000ffffff00ffffffffffffffaaaa00aa00ff00ff00fffffffffc00fc00
  | 1, 7 => 0xccffccff00000000fffffffffafafafaaaaaaaaaaaa0aaa0aaaaaaaaaa88aa8800ff00ff00ff000000ff00ff00cc00ccfffcfffcccccccccfff0fff000000000
  | 1, 8 => 0xffffffaaffff0000ffffffffffffaaaaffffffccffffccccf0f0f0f0ffffffff0000000005050505ffffffccffffffcc0033003300330033fffffffffffffff0
  | 1, 9 => 0xccccccccccccffff000055550000555500000000000f000fffffcccc00000000ffffff00ffffcc000003000300030003000000000000333300ff00ff00aa00aa
  | 1, 10 => 0xaaaaaaaaaaaaffffffff00ff00000000ffffffccff00ff000000003300000033fffffefefffffefe0000000000005555fffffafaaaaaaaaaaaaaaaaaaaaaaa00
  | 1, 11 => 0xfffafffafffafffa0000000003030303ff00ff00ff33ff33cccccccccfcfcfcf00000000fcfcfcfcffff00ffffff00ffaaaaaaaaffaaffaaf0f0f0fff0f0f0ff
  | 1, 12 => 0x111100001111ffff00ffffff0000000000550000005500000000ffffff0000000000fffff0f0fc00fc00fc00fc00aaaaaaffaaaaaafff0f0f0f0fff0fff0
  | 1, 13 => 0xaaffaaffaaaaaaaaf000f000ff00ff00fffffffcfffffffcfffffffffffffafafffffa00fffffa00aaaaaaaabbbbbbbbaaffaaff0000000000000000ffffaaaa
  | 1, 14 => 0xffaaffaa00000000fff0fff0ff00ff00ff00ffffccccccccccccc0c0ffffffff000000fffffefffefffefffefffffffafffffffa0000000000550055
  | 1, 15 => 0xf000f000f000fff00f000ff00f000ffff0000ffff00fffffffffffffffcfcfffffffffefefefe00000000eeeeeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40e03022050410030c0050e0302010f51f1e03061d51c0a03061b51a191817025160a03061550e080302145130e12021150e0710030f50e0803060c50b0d0a060c50b0a0206095080302060050407030605504030201005
  | 5, 0, 1 => 0x2b0a03062c5162b0a061150e2a0802065042903020051f2827020650b2602061d51f0a03062551f2103061d50e220803025240a02061b5040e100c1150e10030c0f5100302000f51f230a060c5040e22030251f210a06115
  | 5, 0, 2 => 0xe100803025042a07060050e2203020f5030206320051f0a02063150e0803023050e2d03020f52f0803020651e0a03061b5042a10020052f2a02060f50e2903020f5040e2d030c50d0a02062e5042d0302005260a03062c5
  | 5, 0, 3 => 0xe0803023750e1003020f5041003020550410030200513360e030c5340e03020f52f1003020f50e2a07060f5130e03023550e0803020651f1c03061d504340e030c513330302005
  | 6, 0, 0 => 0xe2a4602060f6000e430a03062c6001a0e0a403e45600133b0e03021d6001a440a030206600160e430a06116001a0e0a0342066001a0a410306006001a0e2a02060f6000e0a403f3e3d600040e080302066001a0e0a02063c6001f3b0302061d6001a0e0a060c3a60004180e39030261f380e0a0302067
  | 6, 0, 1 => 0x40e2903025001a0e0a02064e6001a0e0a0237116001a0e0a03024d600160e4703061d6001a4c0e4b030660003060c1d003d6001a4a0e0a403e6001a490a030600600040b0e1003026001a0e403f3e1d60016480a03061b6001a100a0211006000e0a4702062e6001f040e0703066002f0a03060c3d6
  | 6, 0, 2 => 0x1a0a020611056000b0d0e0a02066001a510e03021d6001a0e3303060c60004340e0a03026001a0e0302501d6000446030230006000e08460302066001a0e0a03064f6001f0b180a3f0260000042f2a0206500041a2f03060c6001a33030206006001a0e080302066001a240e0a060c6001a0e100a0c116
  | 6, 0, 3 => 0x1f1c0a0306500581a0e0a403f600100a0302003d6001a0a030206156001a0e0302063560000040e2d03025001a1c0e03061d6001f570a02062e6000e560302063d6000e2a02061d3d600040e104003026000413191803026000016550a03065001a0e0a3f3e546001a0e0a0206536000e275202063d6
  | 6, 0, 4 => 0x41a100302006001a0e600a3f3e6001a180e5f0a03600040e5e03025d6001a275c0206006001a1003021d006001a1918273f02600000b5b0a02065001a2f0302060f6000e100a030c3d6001a2a0a0230006001f1a190302146000e03061d5a3d6000e0a0302373d6001a0e030206596000443030206006
  | 6, 0, 5 => 0xe0a02063a3d6001f64570a020660000040e2a10025000e460302300f600631a0e4b0306600041a0e10030c6000a030206053d6000410460302006001a2d0a030200600040b0e0703066000e060c111d3d6001a0e0302371d6001a070a0611006001a0e0a0302626002f460302060f60013610a0302006
  | 6, 0, 6 => 0x41a03020605600040e1003020f600046a0e100302600641a0e0a3f3e6001a0302061d056001a690e3903026001a0a300c11006001f680a03060c6001f1e0a0302066001a360e03060c6001a4b036706006001a0e0a0206666001f0b570a02306001a0e2d0a030c60019650302063d600040e460302376
  | 6, 0, 7 => 0x4180e1003026001a700302066f6002f0302061d3d6001f160a03066e6001a0d0a03060c6000e430302060f6001a2a100a02006001a0e0302066d6040b160e0a40067001a0a030206096000446030206056001f16194b03066001f6c0302061d600041a0e02063a6001a6b0a02060060013360e0a03026
  | 6, 0, 8 => 0x1a0e75030206600041a070306006000a03300c003d6001a2a0a0206006001a0703061d006001a710302061d6001a0a03140c006000e104603020f6007403020600736001a240e02061d6001a0e1003020f600130a03720200600040e43020611600070a0306003d600710a0302063d600000e030206325
  | 6, 0, 9 => 0xe460302060f6001a790302060060004162f03020660078040e1003026000004340e030250000042f1003025001a03300c1d006001f0b770a020660000040e2a0706500162b0e0a03066000e0a7602062e60004130e273f026000407460306006000e7403060c736001a2a0a020605600001f240a02065
  | 6, 0, 10 => 0xe070a06113d6001a2a070a06006001a5e390302006001a0e0a03067a6000b6c0e02061d6000e275c02063d6000e1003021d3d6001f280a0302066000e080302060f6001f210a0302066000439030206006001a1e0e0a06116003b0a0302061b60004480e10030260000130e3303025001a170a0206006
  | 6, 0, 11 => 0xe0a300c113d6000e0a037f063d61f1a180a5203027000e0a7e02063d6000413690e03026001a0a030262006001a180e2752026001a0e0a140c1160004130e7d03026001a0e7c03021d6001a340e0a030c6001f0b7b0a02066000e0a080302066001a2b0a020611600130e0a7202116001a0e0302146f6
  | 6, 0, 12 => 0xa030214003d6001a1e0e03061d6000302061d843d6000e390302060f6000013360e03025001a0a030230056001a0a030206836008203020681006001f16480a06116001a0e300c111d6001a0e0a03620c6001a0e0a0302806001a180e5603026001f680302061d600042f0e2a0206600041a0e0706116
  | 6, 0, 13 => 0x434190e03026006c0e0a02062e6000446030214006001a260302061d600040e030206326000302301d003d6001f24190a02066001a0302141d0060004100a0302006000e0a03140c3d600044603060c00600001f1e0a030650000040e1003025001a190e03140c6001a0a030686006001a0a030206856
  | 6, 0, 14 => 0x46030206000f6001a19185203026001f164803061d6001a0e0a030237600160a037206006001a100a0302056001f168c0a03066001a100a030200600040302068b006001a0e0302068a6000e460302370f6001a0e030289886001a190e1702066000e03300c1d3d60019700302063d6001a0e0a0387066
  | 6, 0, 15 => 0x8d040e10030261a190e0a403f3e700000e0803020650000040e0302015000e460302140f6000e0302371d3d6000e0a0302623d6001a340e03021d600040e46060c116000410030206006001a0a030206056000e100a03020f60004130e5e030c6000e4603060c0f6006c0a0302061b60004135e0302006
  | 6, 1, 0 => 0x4190e1003026001a0a03020100600133b0e0a030c600160e0a720611600000b260a0206500130e5e03020f6001a0a403f3e006001a0e0a03028f600040e46030262600042f0e1003026001f3b0a03060c600190e0302143d6001f16570a40066000e0302068b0f6001a0e0302621d6000e03021d8e3d6
  | 6, 1, 1 => 0x1a0e0a0302936381a180e0a030270004130e0302926001a0e0302911d6001a19183903026001f040e100302600820e7403020660016430a030600600680a0302061b60004680e03060c60000040e10030c50000041003020050090040e1003026000e100302060f6000e0302141d3d6000461030206006
  | 6, 1, 2 => 0x951a19030206600680e0302060f600000e1003020f5001a0a030206946001a060c111d006001a2f0a060c116000e610302060f6000a060c11003d6001a0a030237006001a650302066f6
  | 7, 0, 0 => 0x130e0a3f03023d700001a990e0302066001a180e0a3e0211700161a0e2a0a02067001a0e0a020611817001a0a03980206007131a570e0a033e028001a180a0302061b71f1a0e0a52030206800001a0e2a100a026000b1a0a030230007001f131a180a0302700130a030206003d7001a0e0a03020697700781a0e4b0302067001a0e960a0302067
  | 7, 0, 1 => 0x130e0a037202600740a030206003d7005e0a030206003d7000413180e0a0302700381a0e0a0302067001a0e0a039d0206700001a0a030214006001f0b0e0a4002067001a4b0a03023000700000e070a03063d6001a770e0a03060c7001a190e0302301d7000e0a9c0302063d7001a0a0302069200700131a0e0a9b03027009a0e0a0302063d7
  | 7, 0, 2 => 0xe0a0302301d3d7000e400302061d3d7001a0a039e020600700000a030230003d6001f1a19650302067001f1a4a0a0302067001a2f0e0a0206117001a6a0e100a0302700131a0302061d00700041a0e2a0302067000b1a0e0a03300c700041a190e030230700131a0e0a030245700130e0a03060c3d700001a2b0a030206600161a0e4b0a03307
  | 7, 0, 3 => 0x1a0e0a03140c6001a2f480a030206700001a0e120302066001aa10e0a03060c7001a0ea00302061d700040e0a0302303d716131a0e0a4003068009a1a0e0302061d700131a0e3f03021d700001a2f0a0302306009a1a0e0a7e0206700000e74030206736001a270a03060c0070016480e0a03063d7001a9f0e0a0302067000b1a190e2702067
  | 7, 0, 4 => 0x1a0a46030206057001f1a480a400306700781a0e0a0302307001a190e4b033e06700161a0e790302067001a0a0302a406007001a0e0302061da37001a0e0a030230a27001a5e0302061d00700161a8c0e0a0306700161a0a020611007000e740a03060c3d700131a4a0e0a0302700001a0e0703061d6000e5e0a03060c3d700001a260a0302066
  | 7, 0, 5 => 0x1f1a0e0a0302147001a0e0a0206a911700041a5e03020600700001a0302301d006001a8c0e0a3f03027001a0e070a400306700001a0ea80a03026001a0e0aa7030206700001aa60a03020660000041a0e070306600000e0a03300c3d600001a0e2a0a02066001a0a030206002c700a51a0e0a0302067000b0e270a02063d700131a0e03060c1d7
  | 7, 0, 6 => 0x641a710a030206700131a0e0a3e02117001f0e0a0302303d700041a0e0302301d70000040e074603066001a180e100a03027001f190a0302063d7008d1a190e0302067001a0a40030230007000e4b0a033e063d7001a180e270a3f02700161a480e03061d700180e0a0206113d7161a0e5e0a400306800aa1a0e0a03060c700581a0e790302067
  | 7, 0, 7 => 0x901a0e0a020611700041a0e5e03060c700001a0e03300c1d6001a0e0a030206057001a0e0a0206111b700161a7b0e0a03067001a0e96070a0306700001a19700302066001a6a0e0a0302067000b1a0e2702061d700ac1a0e0a0302067001a0e430a020611700001a0eab0a02066001a570e0a0302147001a0e0a03a4060c700161a0e0a4003307
  | 7, 0, 8 => 0x1a0e0a030206ae7001f1a0e0302301d7001f1a190302061d7001a480a0302061b7000e0a030206543d700001a0e790302066001a180e0206111d700040b1a0e270206700001f16480a03066001a0302061d003d7008d0e0a0302063d700ad1a0a03020600700570e0a0302303d7001a0e0a0302060f7000a030206003d737000b1a0e0a3f3e027
  | 7, 0, 9 => 0xb1a570e0a060c7001a570e0302301d700b30e0a0302063d700b21a0e0a0302067001a0e03060c1d3d7001a0a03028906007000e0a03060c3d737000e0a030206b13d7001f041a19030206700041a0e4b033e06700b01a0e0a030206700180e0a033e023d70004130e5e0a03027000e0a460302060f700001a0e170a0206600af1a0e0a0302067
  | 7, 0, 10 => 0x1a070a460306007000e270302063d737000e0ab60302063d7001a0e030206541d7001a0e0302061d817001a0a3f03060c007001a0e0a03060c6f7000e0a40033e063d7002f0e0a0302063d7001a0ab50302060070000040e390302066000e0a650302063d7001a0a03670206007001a0e0302061db47008d1a0e0302061d7001a0e470302061d7
  | 7, 0, 11 => 0x1a0e0302061dba700001a2f100a03026001a0e270302066f700001a0eb90a0306600001a0e2a070a06600160a030206003d7001a190e60030206700001a0e5e3903026000b1a0e0a9b02067000b0e0a3f02063d70b131a0e0a033e0280000040eb80302066001a0eb70a0302067001f1a0a030206a27001a180e033e021d700131a0e270a3f027
  | 7, 0, 12 => 0x161a2f0a0302067001f160e0a0302307001a0e0a030206bb7001f16190a0302067001a0e40033e061d700001a210e0a03066001a2f0e0302061d7000b1a0e0a0206457000e0302061d3d0f7001a180a0302066f71f040b0e0a0302068001a0e4b0a0230117001f19680a030206700001a340e0a03026008d040e46030206700ad1a0e0a0302147
  | 7, 0, 13 => 0x1a480e100a03027000b1a0e3f02061d700161a570e0a40067001a190e52030206700041a0e0a0302bc700480e0a0206113d7001a240e0a0302067001a0a76030206007001a0e0a9e020611700041a2f0e0302067001f0b0e0a03060c7001a0e0302061d2e700041a0e650302067000e600a0302063d7001f160e4b0a03067000e0a030206a93d7
  | 7, 0, 14 => 0x1a0a3903020600700001a0e0a030262600900e0a0302063d700042f0e460302067041a570e0a4002068001a0e03bf02061d700be1a0e0a4002067001a8c0e0a0206117001a3b0e0a03060c7001f570a0302063d7001a190e0a037f067001a0e740302060f7000b1a0e0a0302bd7001a0e5e0302060f700161a0302061d00700001a550a0302066
  | 7, 0, 15 => 0x1a0e0a030206c3700581a0e4b0a03067001a480e0206111d7000e0a0302061d3d700820e0302061d3d700180e0302061d3d7001a0e600302061d700161a0e0a0306c17001a0e0a7603060c7000e0302068b1d3d7001a0e0a0206112c700161ac20e0a03067001f0b180a0302067000e0a520302063d7001a0a030206c100700c01a0e0a0302067
  | 7, 1, 0 => 0x1ac52f0a030206700770e0a0302063d7000b1a0e0a0302147001a180e070a0306700640e0a0302063d7001a190e03980206700901a0e0302061d7001a0e0ac402062e7001a0e0302061d1b7001f1a570302061d700040e0a0302063d700001a2f0a03020660004190e46030206700041a0e600302067000ac4030206003d7001ab80a030206007
  | 7, 1, 1 => 0x131a0e7d0a0302700041a0e0a037f06700041a0e0302061d700581a180e0a03027000e0a039802063d71a190e0a3f033e02800c61a190a030206700001a190e0302146000b0e0a0302303d7001f1a690a0302067001a190e4b03023070000820e030206816000e0ac403060c3d7001a0e0a40020645700ad1a0e0a0206117001a0e0a033e06547
  | 7, 1, 2 => 0x1a0e0a0306866001a180e0302891d7001a2f0e2a0a02067001a190e2703060c7001a770e0302061d700000e0a0302143d6000b1a710a03020670000044603020600600641a0e0302061d7000e4b0a0302303d7001a4a0e0a400206700131a690e0a03027001a19180a3f0302700270a030206003d7000e0a030206923d70090040e460302067
  | 7, 1, 3 => 0x1a0e0a030206ca7001f1a0e0a037f067001a0a030206005d7001f1a0e0a7e0206700041a0a03060c00700160e0a0302061b7001a0e0a030206c97001a0e0302061dc87000b1a0e0302301d700041a770e0302067001f16570a030206700001ac70a030206600130e0302061d3d7001a0e270a02062e7001a19180a03060c7001a0a03060c1d007
  | 7, 1, 4 => 0x160e0a0206113d70000040e100a03026001a0a3f033e02007001a19182703020670000040e4603060c6001a190e2a0a02067001a270302061d007008c0e0a0302063d700041a0e039802067000e270a03060c3d7001a0e0a03cf02067001a0e0a3f0302ce7001a0e0a030206cd7000016cc0e0a03066001acb0e0a030206700161a0a033e06007
  | 7, 1, 5 => 0xe0302301d3d600041a0e4b030230700161a0e100a03027001a0e600a033e067000b1a0e0a0206a2700041a2703020600700041a0e0302069270004680e0a030206700ad1a0e0a0302bc7000e740302061d3d7001a0e0a03060cce7001a0e0a3f03025d700781a0e0a0302d07000e5e0302061d3d700001a0e0302141d6001aa10e0302061d7
  | 7, 1, 6 => 0x1a0e2703060c1d7001a0e0a030206d2700190e0302063d73700041a0a03021400700be1a0a030206007001a0e0302061d887001f040e46030206700480e0302061d3d700001a2f070a0306600000b0e0a470206600001a230e0a02066001a0e0a03060c5d7001a0e039e02061d7001a0e0a40030214700001ad10e0a0302600040e5e0302063d7
  | 7, 1, 7 => 0x1f1a194b0302067001a0e0a0302370f700001a0e070a03306009a1a0e0a0302307001a0e0302a4061d7000b161a0e0a4006700041a0e2703060c7007b0e0a0302063d700161a0e0206111d7001ad30e0a03020670004570e4603020670000040e460302146000b1a0a400206007001a8c0e0302061d7008d1a0e0a3f02067000e0a400302303d7
  | 7, 1, 8 => 0x1a0a9b030206007000a3f030206003d7000e0a0302066f3d7001a0e400302301d700001a0e100a030260016a10e0a0302067001ad60e0302061d70000040e0302068b6001ad50e0a0302067001a0e0a030206d4700041a0e0a03140c700be1a0e0a03060c7001a0e0a020611c17040b1a0e0a400206800001a2a0a0206006001a480e070a03067
  | 7, 1, 9 => 0x160e0a037206600001a0e2a0a060c6001f1a180a03060c7000e0a030289063d7001a0e0ad80302067001a0e0a3f02062e7001a0a0302064500700041a0e27030214700641a0e0a033e067001a190e0a060c117001a7b0e0302061d700161a480e0a03307001a0e0a0302d7067001a0a4603060c007001f1a180a3f0302700041a0e2a0a02067
  | 7, 1, 10 => 0x9a1a0e0a400306700da0e0a0302063d7001a34190e0a03027000b1a0e275c02067001f1a0e2a0a02067000004130e5e0302600000e460302060f600131a180e0a030c7001a3f0302061d007000e0a0302d9063d7001a0a030230003d7000e0a3f03060c3d7001a0d0e0a0302067000e0ab50302063d7001a0a030206000f7000e0302061d3d737
  | 7, 1, 11 => 0x8d1a0e0a0302307001a0e3f03060c1d7001a0e0a060c111d7001a0e0a03300c3d700131a0e56030206700041a0e03028906700001a0a060c11006001a0edd0a0302067001a0e0a03060c0f7001a0e0a03dc02067000e0a0302063ddb7001f0e0ac40302067001a0e6b0a0302067001a21190e0a03067001f1a190a030230700041a0e0302066f7
  | 7, 1, 12 => 0x8d1a0e5c030206700161a0e0a3e06117001a0e0a03023054700041a0e0a060c117001a0e270302060f7001f0b0e0302061d7001a190e030206c170000040e10030206600570e0a4002063d700821a0a030206007001a190e39030206700001a0eb7030206600041a0eb50302067001a0302061d81007001a0a0302068b007001a0e0a030206de7
  | 7, 1, 13 => 0x131a5e0a0302007001a2f0e0a0302307001a192f0a03020670004130e0a3f03027001a0e0a0302e1067001a0e03060c1d817000e0a030206c13d7000e0ae00302063d7001a0e0a0302140f7001a3b0e0302061d700041ada0e0302067000b1a0edf0a02067001ac50e0a0302067001a2b0e0a030206700160e0302061d3d70004130a030206007
  | 7, 1, 14 => 0x4130e27030206700040b0e460302067000e0a0302063de4700161a4b0a0306007001aa60e0a030206700001f3b0a0302066000e0a0302063de3700190e0a03060c3d7001a0e0a0302302e70004130e0a03060c700161a0e070a03067001f1a0e0a060c117001a570e4002061d7001a070a030206007001f161a480a03067000e0ae20302063d7
  | 7, 1, 15 => 0x1a480e0a0230117001a180e0a40033e7001a0e0a030206e57001a0e600a030230700041a0e0a03026270019180a0302063d7000ec40302061d3d7000a0302061d003d7001a100a03020600700041a0e030206c1700820e0a0302060f7001a270a3f020600700190e270302063d70000133b0e0a0302600000e0302061d3d600131a0e5e0a030c7
  | 7, 2, 0 => 0x41a2f0a030206700000a03060c003d6001a0e0a0302301b7001a190a0302061b7001a0e0a030237067001a0e0a030206e77001f1a570a030230700041a190e03060c7001a0e0aa0030206700001a0e0a403f3e6001ae60e0302061d700be1a0e0a033e027001a0e0a46060c11700040a030206003d70b161a0e0a033e068001a190e03060c1d7
  | 7, 2, 1 => 0x781a0e0a03060c71a19180a40030206800041a1918030206700041a0302061d007001a180e0a0302a9700040e0a03060c3d7001ac50e070a0306700001a2f0a03060c6001a19180302061d7000e0a03060c1d3d7000e0a030206ce3d700001a0e0a0302016000e0a700302063d7001a0e270a3f060c7001a740a030206007000b1a180e0a3f027
  | 7, 2, 2 => 0x1a770e0a030230700130e0a0302060f7001a0e0a033e02457001a570e0a403e06700641a0e0a0302307001a0e0302061dce700040e270302063d7001f1a2f0a030206700001a03060c1d006001a0e740a03060c700041a190e0302147000e0a3f033e023d7001a0e0302e9061d70000040e610302066000e270302061d3d7000e0a0302063de87
  | 7, 2, 3 => 0xb0e0a4002063d700781a0e0a0302147000000040e100302500131a0e0a40033e7001a2f0e100a0302700781a180a030206700040e0a0302143d700be0e0a0302063d7001a570e0a02062e7001a039802061d007001a180e0a5203027001a0e0302061d5d7001f0e0a03060c3d700041a0e03060c1d7001a0e0a0302ea06700040e46400302067
  | 7, 2, 4 => 0x1a7d0a03020600700041a0e0302141d700be1a0e0302061d7001f1a0e03060c1d7001f1a480a020611700001a1c0e0a03066001a190e100a03027001f180a0302063d7001a0a03020600737001aeb0e0a0302067000b131a0e0a3f027000a0302a406003d7000004680e0302066000a46030206003d700a10e0a03060c3d7001a0e3f033e021d7
  | 7, 2, 5 => 0x1ab30e0a0302067001a0e0a030206ba70000160e430a03066000e0a03a4060c3d7001f0e0a0302062e7001a460302061d0070013180e0a03023d7000b1a0e4002061d7000e0a4603060c3d700001a0e275202066001a610a030206007001a190e0302060f7000e0a9b0302063d700821a0e030206817001a0e070a020611700130e0302061d817
  | 7, 2, 6 => 0x131a180e0a4003028001f1a770a030206700821a190e030206700041a0e4603060c700131a180e03021d700001a100a0302006001a0e9b0302061d7000e3f0302061d3d7001a690e0a03060c7000e0a0302063d0f700ec1a0e0a030206700161a0e4b0a06117001aa10a0302061b7001f1a180302061d700041a46030206007001f0b0e0a3f02067
  | 7, 2, 7 => 0x1a1e0e0a030206700820e0a0302063d7001a0edf0a03060c7000e0302061d813d700001a0e100a030c6001a0e0302301d3d71a180e270a033e02800001a0e0aa702066000e0a0302303d737000413190e030206700000e0a060c113d600001a0e0a0302376001a0e0302061d0f700641a570e0a0206700041a0e100a03027001a7b0e0a0302307
  | 7, 2, 8 => 0x1f640e0a030206700130e5e0a03023d700131a0e0a0302927000e0a03ee02063d700001a0e060c111d6001a0e0a4003062c700040e460302060f7001ac70e0a0302067001aed0e0a0302067001f1a0e100a03027001a030289061d007000b1a0e0a0206547001a0e0a0302306f7001a0e270a3f3e027001a360e0a0302067001a680e0a03060c7
  | 7, 2, 9 => 0x4180e460302067001a0e0302061dbb70004190e0302063d700001a19650302066001a190e0a0302d0700c61a0e0a3f03027001a0e0302ef061d700190e0302061d3d700041a0e0a03020670004130e0302061d700781a0e650302067131a570e0a400206800001a0a030206056000b1a0e0a403e067001a6c0e0302061d7000e070a0302063d7
  | 7, 2, 10 => 0x1f1a0a0302066f700000302061d003d600780e0a0302063d7000e0a030206a23d700002f0a0302063d6001f1a7b0a0302067000b1a0e600a020670004131a0e5e03027001a570e0a4002307001a0e460302060f700040e0a0302a406700131a0e5e03021d71a570e5e0a4002068001a180e0a030289700c61a0e0a03060c700001f6c0a0302066
  | 7, 2, 11 => 0x1a2f0a400302067000e740a03020673700781a0e0a037f0670000041a2f030206600781a0e0302061d700131a0a3f0302007001a0ef20a0302067001a0e0302061da27001a190e0a03300c700041a0e0a0302d0700040e0302061d3d7001af10e0a030206700001a2f0302061d6001a0e0a030206f07000a40030206003d7041a190e400302068
  | 7, 2, 12 => 0x41a0a0302300070078040e460302067001f1a0e0a0302d07001a190e030206737001f0e0302061d3d700f31a0e0a0302067000419680e0302067001a0a0302301d007000e039802061d3d7001a400302061d0070000042f460302066001a180e0a3903027040b160e0a030206800131a0a03060c007001a0e740302061d700000e03060c1d3d6
  | 7, 2, 13 => 0xe0a0302063df67001a570e070a03067001a280e0a030206700690e0a0302063d700041a0e0a03300c7000e7d0a0302063d7001a0ef50a0302067000b1a0e0a03f40670078680e0a0302067001a0e0302061d3d7001a190a030206ce700001a0a03300c006000e0a0302063d7370000040e46030230600a10e0302061d3d7001a5e0a03060c007
  | 7, 2, 14 => 0x1a690e0a40030206800041a690e0302067001a180e0a03025d700041a0e7d0302067001a690e0302061d700000e100a03023d6001f1a0e0a03300c7001a0a03020681007001f1a190a03060c7001a180e0a060c117000e0a0302063df87001a0a03060c003d7000e0302a4061d3d71a190e0a40033e068000e0a0302063df77000e460302061d3d7
  | 7, 2, 15 => 0xe030289061d3d7001a0e100a40030270000041a0e100302600131a19180a03027000e5e0302063d737001a680e0302061d700fa1a0e0a0302067001a2f0a03020605700001a0e275c0206600001a0e1003021d600951a0e0a030206700f91a0e0a0302067001a6a2f0a0302067001ada0a0302066f7001a0a40033e06007001a0a46030230007
  | 7, 3, 0 => 0x1a180e0a9b0302700040e0a0302065d7001a2f180a030206700da0e0302061d3d700041a0e0a030237700131a0e0a0302ce700c60e0a0302063d700001f680a0302066001a600a03020600700001a360e03020660000040e104603026001a0e0a0302300f700131a0e0a060c117001f1a0a030206ce700001a0e0a7c030260000130e610a03026
  | 7, 3, 1 => 0x1a0e0a060c113d7001a100a46030200700641a0a0302060070000040e46030206600190e0a0302303d7001a190e0a0302147001afb0e0a0302067001a0e0302301d817001a0e5e0a03025d700821a0302061d00700c61a0e0302061d700001a0e0a300c116001a0e0a030206e4700901a0a030206007001a0e5e0a060c117001ae60e0a0302067
  | 7, 3, 2 => 0x40a46030206007
  | 8, 0, 0 => 0xbe1a0e0a0302067001f1a0e0a03060c71a570e0a0302061d800041a0e2703020671f041a0e0a0302068001a0e0a3f033e027041a0e0a033e02068001a0e270302061d7001a0e0afc03020671f1a0e0a0302061d800161a0e0a033e067001a0e0a0302065d700041a0e0a03060c71a190e0a4603020681a180e0a0302063d8001a0a033e0206007
  | 8, 0, 1 => 0x1a480e5e0a03020681a570e0a033e020681a0e4b0a3f030206800001a0e2a0a020661a190e0a0302066f8001f1a180a0302067001a190e0a02061171a77570e0a0302068001a570e0a03060c7001a0a460302060071a69180e0a03020681f1a0e0a033e02068000b1a0e0a4002067131a480e0a0302068041a570e0a030206800041a0e0a0302147
  | 8, 0, 2 => 0x1a0e0a0302303d700001a0a0206110061f1a0e0a460302068001a0e0a0302060f71a0e5e0a0302063d8aa1f1a0e0a0302068161a180e0a03020681a8c0e0a033e02068001a0e0a03020645700131a180e0a03027001a0e0a4603060c7001a0e0a9b0302067000e0a3f0302063d7001a480e0a03023078d0b1a0e0a0302068041a0e0a460302068
  | 8, 0, 3 => 0x1a0e0a3e02061171a690e5e0a030206800821a0e0a0302067001a0e0302061d817001a0e0a0302068b7001a480e0a400306700001a0e0a060c1160b1a190e0a03020681a570e0a460302068ad041a0e0a03020680b1a0e0a0302062e8001a4a0e0a03020671a480e0a0302063d8aa1a570e0a0302068001a0e3f0302061d7001a0e0a0206111d7
  | 8, 0, 4 => 0x161a0e5e0a03020680b1a0e0a0302061d8001a0e070a0302067000b1a0a03020600700131a0e5e0a0302758131a0e0a0302068001f1a480a03020671a0e0a0302063d7381a0e604b0a030206816131a0e0a030206800190e0a0302063d70004130e0a03020671ac2190e0a0302068c61a180e0a03020681a190e4b0a0302068001a6c0e0a0302067
  | 8, 0, 5 => 0xe0a0302061d3d7001a0e100a0302067041a0e4b0a0302068001a0e270a3f0206700000a030206003d6640b1a0e0a03020681a190e0a400302068000b1a0e0a03060c700041a190e030206700161a0e4b0a030671a180e270a030206800161a0e0a0302307001a4b0a030206007001a190e0302061d7040b1a0e0a0302068be1a0e0a3f0302068
  | 8, 0, 6 => 0x41a0e0302061d7001a0a400302060071f1a0e4b0a030206800001a0302061d006001a0e740a030206700000e0a03060c3d600781a0e0a0302067161a0e0a0302063d8001a0e0a030206a271a0e0a9b3f030206800040e0a0302063d71f0b1a0e0a03020681a0e600a40030206800001a2f0a0302066c6131a0e0a03020680b1a0e0a033e02068
  | 8, 0, 7 => 0xe0a460302063d7001f1a0e0302061d7001a0e039802061d7000e0a039e02063d7641a0e0a400302068001a0e0a0302063d700570e0a0302063d700a10e0a0302063d700001a0e03060c1d6131a0e270a0302068041a0e0a4003020680b1a0e0a460302068aa0b1a0e0a03020681a570e4b0a03020681a0e0a400302061d8001f0e0a0302063d7
  | 8, 0, 8 => 0x1f160e0a03020671a0e0a4640030206800041a0e460302067001a0e4b0a02061171a0e270a0302063d858161a0e0a0302068ad1a0e4b0a0302068001a0e460302061d7001a690e0a0302067001a0e610a0302067001a0e7d0a0302067001a0e0a030206737000e0a0302a4063d7001a570e0302061d7001a0e270a03023071f1a0e0a400302068
  | 8, 0, 9 => 0x41a180e0a0302068001a0e2a0a46020671ac20e4b0a03020681a0e0a3f0302063d8001ada0e0302061d71a180e0a0302061d8001a0e0ac4030206700c61a0e0a0302067000b0e0a0302063d7001a190e4b03020670b1a0e4b0a0302068001a0e030289061d7041a0e0a0302060f8001a680e0a030206700001a0e100a03026001a0e0a030206fd7
  | 8, 0, 10 => 0xe0a400302063d7131a0e0a0302061d800131a0a03020600700000e0302061d3d690131a0e0a03020680b1a0e0a5c0302068001a190e0a03023071a190e5e0a0302068781a190e0a03020681a4a570e0a0302068000b1a0e0302061d7001a180e0a03060c7131a190e0a0302068000e4b0a0302063d7001a0e0a037202067001a180e0a3f03027
  | 8, 0, 11 => 0x1f131a0e0a030206800161a480e0a03067041a0e5e0a0302068001a0e0a0302301d7001a0e400302061d778041a0e0a030206800001a0a03023000600131a0e0a03060c7001a5e0a0302060071a180e0a4603020681a190e0a0302063d81a8c180e0a0302068009a1a0e0a030206700131a0e0a3f03027901a0e5e0a030206804131a0e0a0302068
  | 8, 0, 12 => 0x1a19680e0a0302068001a2f0a460302067008d1a0e0a0302067001a0e0a470302067001a0e0a03060c3d7041a0e0a0302063d8001f1a0e0a0302307001f1a190a03020671a0e0a0302061d3d81f1a0e5e0a0302068001a0a030206003d71a69190e0a0302068781f1a0e0a030206800001a0e0a03300c6001a0e5e0a03060c700041a0e0a0302307
  | 8, 0, 13 => 0x1a180e0302061d7001a0e0a52030206700901a0e0a0302067001a0e0a0302061b7001a0e430a030206700180e0a0302063d7001a0e600a03020671a0e0a9b400302068001a0e0a0302062e7001a0e0a40033e067001a2f0e0a0302067001a0e0a650302067001a0e0a4603023071f1a0e0a0302063d8001a0e0a030206547001a0e0a030206817
  | 8, 0, 14 => 0xe740a0302063d7000e5e0a0302063d7001aa10e0a0302067001a0e0a030206927c61f1a0e0a0302068001a0e0a03980206700130e0a0302063d700040e0a460302067001a770e0a0302067001a0e100a460302700641a0e0a030206700041a0e0a03020671a180e0a400302068161a570e0a0302068001a0e0a0302061d700821a0e0302061d7
  | 8, 0, 15 => 0x1a0e0a400302063d8001a0e0a0302066f7001a0e0302061d3d7000e0a0302063d737001a7b0e0a0302067001a0e0a4003023071a0e5e0a40030206800041a0e5e030206700001a0e0302301d61a190e0a3f0302068001a0e0a0302a4067001a0e5e0302061d7001a0e0a460302067131a0e0a40030206800000e0a0302303d600131a0e0302061d7
  | 8, 1, 0 => 0x90041a0e0a0302068001a19180a0302067001a0a0302061d00700001a0e0302061d61f1a0e0a650302068001a0e0ae20302067041a190e0a030206800000e0a0302063d6001a0e0a3903020671a190e0a0302061d8001a3b0e0a0302067001ada0e0a03020671a0e0a0302061d818001a0e0ab50302067001a0e0a0302890670b161a0e0a0302068
  | 8, 1, 1 => 0x1f1a0e0a0302061b8001a0e0a030206ce7001a0e0a7003020670000040e4603020661a2f0e0a460302068041a0e0a0302061d800041a0a0302060071a0e274b0a0302068
  | 9, 0, 0 => 0x1f1a0e0a0302067001a0e0a03060c6041a0e0a03020671a0e0a0302061d7001a0a0302060061a190e0a03020671a0e0a3f03020671a0e270a0302067001a0e0a0302066161a0e0a03020671a0e0a0302063d71a480e0a0302067001a0e0a03023061a0e5e0a0302067131a0e0a03020671a180e0a0302067
  | 9, 0, 1 => 0x1a0e0a400302067001a0e0302061d6000e0a0302063d61a0e0a460302067
  | 10, 0, 0 => 0x1a0e0a0302066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3f07c00780038e73f800fffffffff80ffc00000000f03ff8000000f3f07cff87ffc718cf800fffffff
  | 0, 1 => 0x7f003ffff07ff000000007ff0000000fffff0c0f83f800f03ff800780ffc0000f800fffffff007f003ffff
  | 0, 2 => 0xf03ff80f8000f3f07cf800fffffff00000000000f8780038e730780ffc0000ffff0fc007f00780038e73
  | 0, 3 => 0xffff000000000000f3f07cf87f003ffff00000f3f07c0000ffffffff800000000007ffffc000007ff0038e73
  | 0, 4 => 0x780fffff8007ff0000000fffff0c0f830000f03ff800000f03ff80007f003ffff00000f3f07cff80ffc0000
  | 0, 5 => 0x7ff000000007ff0fc007f00780038e7307fff0c0f8307ff00000000000f03ff80000000000000000f000000
  | 0, 6 => 0x7f003ffff0780ffc0000f87f003ffff00780038e730780ffc0000ff80ffc0000ffff0fc007fff87ffc718c
  | 0, 7 => 0x78f03fff300780f3fe7f07fffffffffffff0fc007f00000000000ffff0fc007f00000000000f800f000000
  | 0, 8 => 0xff870fc000c07ff00c00030000000000000000f3ffff00000f3f07c0000ff3fffc
  | 0, 9 => 0xfffff0c0f83ffff0f0007cff80ffc718000000f000000780ffff07c07fff03fff300000f3f07c07ff0f3f07c
  | 0, 10 => 0x7fff03ff800000f00000007ff0000000ffff00c0003ffff0fc00000000f00000000780038e73007f003fe7f
  | 0, 11 => 0xf3f07c07f8fff8e730787ffc718c0000f00000007ff000000000000f3f07cf878003fe7ff8780f3fe7f
  | 0, 12 => 0xf00000ffff0fc007f07800000000f800ff3fffcf8000f00000ff80ffc0000000000000000780ffffffc
  | 0, 13 => 0xf800003fffff800f0c0f83f87f003ffff000000000000000f03ff8007ff0038e7307fffff8e7300000000000
  | 0, 14 => 0x7fffffff80000000000000787ffc000c07fffffffff0780ffc0000000000000000000000000007800000000
  | 0, 15 => 0xf000000000003f00007f8ffffe7f00780038e7307ffff3fffcfffff0c0f8300000f00000ffffffc0000
  | 1, 0 => 0xfff07ffffff0c0f83f800fffffff07ff0000000f800ffffffff87f003fffff8000000000007f0038e7f
  | 1, 1 => 0xff87ffc000000780038e73ff80fffff8007ff0f3fe7fffffffffffff87f003fffff87f003ffff007f0038e73
  | 1, 2 => 0xff8700c00000000ff3fffcff800000000f800ff3fffc0078003fffff807000718c0078003fffffff8fff8e73
  | 1, 3 => 0x7fff0c0f8307fffffffff007f0f3ffff0780ffc00000078ff3ffffffff0f3f07c0780ffc0000f87f0f3ffff
  | 1, 4 => 0xf03ff8007ff0000000ff80f00000007fffffffff007f003ff80f8000fc007f07ffffffffff800f03ff80
  | 1, 5 => 0xff80ffffffc0000003ffffff80ffff07cfff8ffffe7f0000f03ff80fffff03ff80ff87f0c018000780038e73
  | 1, 6 => 0x780ffc000007800f0000000000f000000000003fffc07ffffc0000fffffff8e730780ffc0000f800ff00000
  | 1, 7 => 0xf8000000000f878f03fff300000038e0000000038070f87f0000000f800003f07c00000f3f07c00000000000
  | 1, 8 => 0x7ff0000000ffff0038e7307ff0f3f07c07fffffffff07870fc000c07ffffff07cf87f0000f83fffffffff80
  | 1, 9 => 0xffffffff800ffc718c007f000007f0000000000007ff0f00000f87f00000030000f0c0f83f8780038e73
  | 1, 10 => 0x78ffffffff80000000000780ffc0000f8000000f8307ffff3ffff0000ffc718c00780038e7300780000000
  | 1, 11 => 0x7f8ffffff307ff00c000307ffffc0f8307ff0fff07f0000ff3fffcffff003ffff07f8fff8e73f800f03ffff
  | 1, 12 => 0xf800f0c0180ffff0000000f800000718c07ffffc000007fff03ff800000ff00000f878003ffff0780fffff80
  | 1, 13 => 0xf8780038e730780ffc000007ffffffffcfffff03fff307fff00000007fff0f8ff3f800000000007ff0038e73
  | 1, 14 => 0x7f8fff8e730780fffff800780fffffff0000003f000f800003ffff07f8fffffff07ffffffff30007000718c
  | 1, 15 => 0xf87f000007f0780f00000007ff003ffffffffff3fffcf878ff3ffff00780f3fe7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5509afbf07c08f81178e733800336db5bffe4ffedb5b2212f23ff8011092f3f07cb307660718c7800bbedb5b
  | 0, 1 => 0x1b00124a487ff44124a4e7ffccb6da4eef6d0c0f83fe56fabffca47a0ffc92111800334925b441b88924a4
  | 0, 2 => 0x66b2fbfff91fd4dafbf97e6000b3c931108e01168a53fcfc99fcf7b5fe0ffeda5bdded0dc007f4cf899f8e73
  | 0, 3 => 0xffffccb6dee9d4d2f3f87eb85f0036deeb54daf3f97c00003349211fc4488a494ac7ffffdb6b58fff557aef7
  | 0, 4 => 0x67b2fffff91b7ffcc36dec2ab25040f83e656fabff80ae56f23ffc24cfb99faef7d54dafbf07cb3046605108
  | 0, 5 => 0xc7ffcc924a401a905400356cf899fcf7302b250406819fff4c36cee6612fabff804ce099e8a53c656fa9b680
  | 0, 6 => 0x8fb117aef7cfe4ffe9a53301b00165acccfc99f8e736fe0ffedb53bbe4776db5b51a90dc003df707ee8718c
  | 0, 7 => 0x2afaf37fff319f93f7fe7f03bb775b6b519a9054007f8c44002084299ed054007f44a099c8211fee4fbedb5b
  | 0, 8 => 0x3000882494844008880000d5050c8000c87ff44524a5540088a404811092f3f07c3949af3f97e331bff3fffc
  | 0, 9 => 0x62b2d0c0781dded0d8007ef706ee87188c54daf9b03457a9ffff27daffff77fff75d49afbf87e97ff6f3f4fc
  | 0, 10 => 0xa7fff63ffa446a0fbc9211d7ffccb64eccce400c0003dded0dc007f02a0f3492119cfc197ce7b98ff117eeff
  | 0, 11 => 0x55a9bfff27d4ff8fff9e73030366030844600fa89200afffc436de61109273f07cb85d0036d6efdfdbffff7f
  | 0, 12 => 0x1a03f4921189ed054003747a0cc80000ff5fffbfffefde4bfedb5bf704ee851084c4088a084277bbffffffd
  | 0, 13 => 0x3800002494a680090c0b03181b00124eea44480249007612fabffc8cfffddfaef7cffffffbef7c4448880000
  | 0, 14 => 0xe7fffffffb52840802494247a1ffc921547bbffdb6b503a077492111840082484a875f44124a407a05548211
  | 0, 15 => 0x11092f3f07c2212e23fd805ff9ffffe7f38f8997cf7bb7ffff3fffcc6b650c068145a0bfc9211fffffffffff
  | 1, 0 => 0x11092f7f07daaf65040f833800222594a83ff44124a43000334d319fc5f88b6deeb844002494a08f91178e77
  | 1, 1 => 0xf707ee8718c08f81178e73fff6fffffdb9fff7f7feffbbff777ffff885f00124a6b8ff117efff885f0032ce6
  | 1, 2 => 0xc4040080000771bffbfffcffe4ddecb5b7800bbadb5a08f81178e73b007000618c38fb117effffffcfffdf7b
  | 1, 3 => 0x87ff54526a513bb7f7f6fd111b2f3f4fc07a077492113bfbff7ffffffffefbfdfee7e4ffedb11b95f2f3fdfe
  | 1, 4 => 0x3a52fa3ffcac7ffddda6b5ffe4feadb4a0bfb777bef7a05f0036da4580009c005b87ff775b6b5ba56f23ffca
  | 1, 5 => 0xfffffffffff00000000000ffedffffb7ffffdfffff7f6e52fabffc2fffffebffeee606c0801805cf899fce7b
  | 1, 6 => 0x77a0ffedb5907a06f090104500af89010301b0036dec87ff775b6b5fffffffffff03a07749211ff44ffadb5a
  | 1, 7 => 0xb844082494afefefbffffb08f01178e5308e81178a73b85f0036deeb84d003696e7509afbf97c640088a4900
  | 1, 8 => 0xcfffccb2ce6ffffddfefffd7ffefbf4fc23bbf77ffb501010400004d7ffffff6fda8560000d82fffffffffff
  | 1, 9 => 0x11093f7f27d7000aa851080009000002494440824048c7ffef9b4b48844000000200001040201b85c0034d6a
  | 1, 10 => 0x8f83379e73bc44002494ad7e4ffed25928000000902bfffff7ffff00002201000acfc917cf7308f81178e73
  | 1, 11 => 0x6ffaffffff300a0004000147b2ffc969111a92f7f07d031b771b6b4bfff4436dee0bf87779e733a12f23ffca
  | 1, 12 => 0x60008080100bfff4436dee3000000410803bb775b6b503bb761b6a40300ff0921038f8117cf7b23b2f77ff91
  | 1, 13 => 0xb8fc117cf7b03a0f749211f7ffffffffdfffffffffff87fff75b6b50afa5178ef3b844002494a03bb555a6b5
  | 1, 14 => 0x3b8775963103b2775b69147a0ffc921111092e3f06cfc4488a494a7ffbfffffffefffffffff700030002084
  | 1, 15 => 0x984d000006e07a0f60920087ff44124a4ffffffbfffefffffffffff01b9375b635
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 254 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 254 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 254 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 254 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 5 => 125
  | 6 => 1085
  | 7 => 2136
  | 8 => 498
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x60da95f5608404cd602e80765dbcb52b5b24ff2b5aa46af858ac77a958a0384e585717655808bd31538e4e2d5281f6e1516c310a4f9b51c14f71a5684e42fa504ba9d3944a96ef874923995444742a734264e1e8425614a941be434b3ed0108f3bd981c43bc9399036ee0b633570496c356c28b43443fbfc3394d97f325e33b72fb8e9022f4d4b7c2d9482502d6e271b2d68a4202cdd2f582aa274d6291fc7912546a67f24769aac2191b0bb206b83061f581d991ea12c531dae13231afc3d3b16b966a9165727c21362657312ca7e8c10b540010e0292540ccb6bea0a1bd75a08b4332f07a6854e079fe68807973c0f05d6948902e982d3019edeca00aef90d
  | 5, 1 => 0xfdaaf42dfc527c98e7b0891be193a6f0e157845fde99bd94d941b296d2a25063d0bae891cdeb98c7cb9534c7cb9397b8c89da181c7116ed5bf0dea41bcc290f2b9ddb5ceb53a2844b078ca6fb0055ae8af00b32cad3bd2cbad26c367ac5a4af3aa57f250a6d94e0ca65d00a2a210d1cb9d5f50f39c6840809bf6abd6996359d5955987d594339d3891a3e77c90e037539051135e9030968f8fab436a8f514f388f20d2828e2fe7498aa09642886abba18740cb3185a39451839b07fb813641538097bd5779a6cfdc76f660bc745dba23745a672571b42b996f7b3ab36cebcd6b6bef37cd666596ee6610b0bb6341bfd762c855d8
  | 6, 0 => 0x8bb56c808a115d808816f3c08620bbc08398e8408113afa07f2277f07f0940f07eddb7707e5456a07d0354107c9396c07c9039907a8e414078aa6e80779e428075a3c440741e60a06da5d19063eb5690630b47a05fcea2e05fc91eb05eabb9705d843ec05c54fb8058fb216055b34bd04cdf99404ab0cbb0496165b0484aa6f0446c582040e93a603e97c2003df1df803ac249f039208d6034099cd03207bf202ffd07002ed76e002ae374702927b050285afee024b617401c3bc7d019d43d0017ebfc1017bc2880164ad4a0129a41b011a8e4400f1a92900bf18a700b7d2340091daa40090f864008862a50059885900476be2003609f0001ad81f00151c68
  | 6, 1 => 0x13184b0412fa696912f43ffe12bef5ae12b5948112a9a75e12a447f2125cd5f5120428be1143fa85113a925310fdcf4610cf6e2e10b1aed210a3b788109cdc0a108d2ef0108ba8a9107efe55101782c80ff5ac130ff3aced0fcc34bc0fc472130fb71aff0f9a1f1c0f8e2b7c0f8824e90f7f57400f293a130ed5a77c0eba320c0ea578f40e834a730e65c9820e2146200dff31450dee402b0dcf85ae0dcebac60d705e4c0d2510460cdf040e0c5be1980c18cba10c0249c10bdd9cb90bd88d5a0bd4b1ba0b54c5740af9cc520ab80c670ab1918c0aa1a23b0a3f874a0a32a2b60a31f4fa0a2dca7609fa4f0909f11d6d094075f109195570091583ce08d7f62e
  | 6, 2 => 0x1db8e9ca1d73bbff1d5b97f41ce9a50b1cb5070a1c89f04f1c660f9a1c5d1ec61c1c38e51bdc203c1bc7e50a1b89dfd71b76a7e51ae554351ac1c4da1aafa0541aace10f1a97ec0a1a5d94531a2c019b1a1faa901a158d3b19e374a419e0fc1619bd668d19a4c6871996d3a0196ca1d118af80cd18a48b1d18574f711819586617d7dd8917ba9f9317a19b701782dbd4177c24c617563cab175415f816f8a2b716d6d09316c79ec816c0d6f2167270b2166be595165c684c16597d23164cdf49163ee1681609a14c16034669157f2c9b154ed0c3153c883b152894da1520a2ff14f112671459b9381428eab414166b2a13810b82137c55641351a97513457775
  | 6, 3 => 0x277c494d2758d89b272b4f07272a058426d9581026c8b869268628a4267b850c26090fea25e7033c25b515bc254f9c342529416124fb8ded24f266bc24dc4a8924d1239224cb5a8824b6fa58248fac64248274aa2475901f24705666245633f4244c2bbe24443c6b2402d8e5238494b0232f66fe22f7085c22edc27c22c34837228560902282fc9d227ab8142272e824226ade83221ccec721f40ce021a84b1b21935dd2216433a5215313e9210efa1120c2bed620b3056120a52ffb201c965c1ff2102c1fd528dc1fbf3ceb1fbdd8d01f776ff91f17b8491eed5f181ee5e3ad1eacad181e90bd9f1e5d01b71e5212b71e0b9a8c1e06cafd1de116e81dccc0fc
  | 6, 4 => 0x335391b9332d0163330864a332e34922324f85183204226431fe9b8531ebf9b431dead6331c21aa631b943cb316b67c9313c8fa23080f7a2307fd5a43055683e300c4a222fa116792f77968f2f581e4f2f074d8d2eee73662ee988632ee1413f2eab36602e9bfc242e8b01f82e852e2f2e5701362d8a3db72d7a8cbc2d676a9a2d42f9ae2d1da2cd2cfa7d492cf5eb502cdf17fd2cd3bb042c9cfbe12c692cb12c1b4a8c2ba8843d2b0af04f2ad8b4fe2abf02332ab3b9702a96af762a8d3c732a6c912229ec033029c07ba329b78ded29a845422916daf828da21d628b9c9c728b14ed028a9b2a3288aeb7b288899a12841a3c9282a191f27ab8edf2792a3eb
  | 6, 5 => 0x3ef14cd93ebf5c103dcea4a73dcc21b53d6ac0bd3cc117773cc096733ca94b9d3c7c90803c6ecfcd3c1244713c0a0b453c07c4dd3bfd06563bcc4b8e3bc132653b7296e23b45a8fa3b0fb5c53a99a9f63a97d29a3a8b73bd3a8a8f153a8465aa39fb5db839efa32739a77766395eae05393630d9392d4d9a38fab25f38996d93388cacc03883b06c384a469a3844f33338383f79381d549c380f240137f2c06537b03d87378db0d137471223372a3b33367dc898360dd25735ca1dc9358d181c3568b24435543733351634a534bd92e334bd11df34b9a36934b1b3d93490825e346cb145340c0ddf33f283bd33d88edc3390e8573373b9c9336f124e335aca75
  | 6, 6 => 0x488a13664889706548893a7a4886dea64834e71d4802432547f0c1ec47b74cd347b02abb476d8aaf471e576f46d0c2f746c83065462475f5459be4e1459760dc45864e6a4571d5c4456b35304559780a454c3ab6451a7cea450aca0a44cc218d4479c3844448a5474421a80f43daf29c43cfd02243aebfc6439cf8a6438fc4a24383331d42d4bebe42ad9c65428c883442792c7f4274d13141a8a25f41a86b5941a5b2e7418260784181fbe1417a81cf4138cc79412982ce4127d93f41116cf240c8f13b40b90f4940a6f09b409e512f409bedcf40903154402b2d50401a586b401260883fda785c3f9343d33f8599403f6a061b3f67d1b43f25fd303ef46e2a
  | 6, 7 => 0x54472c415416f88a5410ada553ddd8b053da5ec753d9178553d67bbd53ba70a553b6362653aadfbc539f0b0e532cafce532180925271ac41526bc17a51fcb6ce518e5f3f51257e1d50fbe2dd50e7ffc850974e52502e0db94fdb9f074fd2f5234fb3e0ad4fb16c0a4f780cbc4f7123154f5a6fd74f535f134f2898e84eaeba3f4e838fd64ddec60e4d65a43b4d4fbf4a4d35b9f34cc528d04c9daadc4c9ca0254c7d48184c229a814bd6da334bd462174bb6ec114ba07d3a4ba0153e4b856fb84b6882954b3060ba4b2f78054b0ea7ab4ae9b8ad4a8f3f664a42829849ac5aa84988d31c49858075497e0663497a13f0496ab95a49266215491ee4d848facd01
  | 6, 8 => 0x628562b162580cdf6257f3b561e2179a619577526108626f610824bd60fbb54460dc4fec60d3876560c89a7360a95c2b60a1bfe560868aa260220ff05fbe902e5f824c8a5f72a2e65f31b6b85eda205b5eba60df5e8bb1c25e6b35135e46b5315df43f4a5de7f38a5d9ef9a05d4f18e75cdf6cf95bf22aa55b959d335b890bef5b6c088b5b4b64ed5ad1c1b55aadc3b95a988a4f5a7232805a6401e55a5c0a245a4d84f35a2cc3f459b311775996feca5986a995594e50d358b2cdaf581d369c579e65f257349fba57151ed656882d2e5672690a56690c84565effba5629f48555e04c8655a88e455582c3e75582bfad5553148454fa7fb954b04fe2545e7b1b
  | 6, 9 => 0x6e293ffb6df72d036d6870fb6d5b7d4f6d53b41f6d11c6576cb32e136cacac656c3f97806bf75fd76bdb40cc6bc520cd6bb5cefa6ba02fdb6b9110b06b5897816b50b1166b2ac9b66a8f7ecd6a62c5fb6a5ee37e69d1e49469d154e669a151a269904ec968b528f368b265ff67ff9a2e67ea1ea167ae2a0667abcd68677fee306776277a6756107967353b4c6703da4166fd441266f42d2766427f5766152bca661467a165f7c3de65bb02d365adac4165778a046572e0626564ec676553f23b65529d7b653d59ad65026a2964ba016964583571644058e863fa90cb639cab47635e23ba635783f26327452263150f02630cbab362f720a762f43bea62d81461
  | 6, 10 => 0x7e4fd77a7dffcae67dcdede77dcaccc77d3d2cd07ce152ef7ca8659f7be36d2d7bd3ba4d7b7902c07b414a387b357ac37b3409fa7ac5131c7ab6d2f37a98c0657a8e90f179dabe1879c5575079bf2de57964477179356a127901cbcf78d6c3f578987801782b7f6f77f13663772afc637720ead27716bb7176f1123b76b8be94760bb9bf75ca69537575c0117528801a752018fc75077d7b74edc7c474d3dbce74d3967174a764047484140c7483755974391d8f73a1c6b7732cfb6a7300c07372ef6dca728b0c5d71e07b3571d4d97a713786d9706b49397065cd797043056970294bff6ffdc76a6fc3a2a26f8372c46f2ee2456f0eb7676e63675c6e4ecbba
  | 6, 11 => 0x8b8de4ab8b6914fc8b53d3b78b37cf798b1f4eda8ab471a18ab2318f8a8aa6d28a4561f48a44b6498a33cfe089f5a01189ea70d589765a2b895bb43d88def13f88cad3bb88be57d288272ad88825b57d87d156fe8796c615875d8dfa87191cef8718785286b551a78686581286548c1f85f2aecf85f1892b85d6dadd85d6c209858ef5c1858ecae585236cee850e93ae84fccbd184e8ca2284d985728467706f842a3f0783d73ee1836fb0fb8365906882f225d882e425b182a3ca7b8272df2481e659b581582fa9810f3ec380e976c380a888ea80854553803391127ff908997f9341817f5106c47ef826717eea6f4e7ee55f0d7e9fb9707e84ba497e7658d4
  | 6, 12 => 0x9cc1b9559c139b059bf624ff9bcab7f79ba41e079a36ce599a0742b199eb939699dc20c29964ff269925b464990cb9e298cec34f9833b31297e3c06d97e0628d976bd5f4972995f196e7d77e9678ca889622da5295aaf5a0959d340c9534255694f7c06194f4de5294bb0fe39481b6a6944f348494123f9e93abc477939e67929391693f9374de7d935d7ebd933689f8927e36f29251fc32923b94a09203be1d91c134cf91ad9bac9176b3fc91617a9290f9298090ab04788fd91ed38f63674f8eeda6648e8452d38df50dbf8d927a558d500c278d46de9a8d2a1b628d0b11f28c78e2518c4baff08c4b0f768c39adcc8c0c482a8c0b847c8c0a501c8bb335ec
  | 6, 13 => 0xb26ad728b20f11f1b1fb7eacb1428448b093c22bb054f7fcb03ee8f2af80502caf0cb95faef0415daeef14f9ae42f227ae0e0b74ad81aed7ad668e7aad403183ad0aa4fface79bbeac420587ac3eb054ab99d814ab2108fbaa9195a4aa7df7d3aa7d31aeaa79f4fca9424abca931e203a8e62d9ca88a1d88a82bb8c1a7f8c28aa7e6b62da7e64a35a7754c63a730b540a679a082a52c1265a4e0dc78a46b4488a3b7432aa38c92c7a2b0e52fa28e1110a21979b7a1975ef1a0c58fbea01b3fd49fe645c99fd4a8ec9f600bdb9f5088be9eb63d339e91c5399e2dbe589dd91c739dbb7f4d9d8783339d400fe49d37a9ea9d3192fd9cdd57e49cc68e7a9cc4a53f
  | 6, 14 => 0xc5fed3c6c5fd5e6bc5e477c5c4a34fb4c411d2c4c3e0ffa5c3a5fa49c34ff2fec2d474bfc25e5e0ec2143418c20d7555c1c92910c19ffbcbc152b6cdc1438dfbc0bef4c0c0920075c050b0ecc045843ebff74d00bfb5eb9abeff635cbefce039bed742dfbe32f81abde12489bd7f55ebbce777e9bce5c403bc9fcb20bc4bb0eabc356b7abbc1cc9abab4e670ba224492b9b0e618b98347cab90a3757b8f5129ab855f272b848deaeb833cf4ab7b15b21b799bc31b787fed5b6f1867ab6de4355b6db4e38b6bb836ab5cd529ab5a42555b589c6b2b585336bb51efccfb4eb2052b4c8bb29b48a7b3eb4458a1bb42f4a0bb3d3764cb3aa4332b2d68814b28084bb
  | 6, 15 => 0xdc5c79b9dc4801a2dc01ffacdbf8a72edbcd1d99db6875dcd9c2dd0ad995553cd8e66236d8cca263d8a89599d806ae55d7ba5dd0d6a83a1bd696d06fd5fcc75cd5c3a60ad5b44c55d4d9d53dd4213359d34e2b7dd2a2040ed23889ebd223065dd1976897d169122dd161a9ead129373cd124be91d0c1b6a5d00a19c5cf994254cf900948cf5fc447cf54d149cedd99d9ce20b3f2ce0ce1bacdc59890cdb1f210cd1f2597cc7b7e00cc22a61bcc12f33bcc03e04ccb4aa6e9cb1fda0bcad7f953ca535851c9eee1f1c99125c7c96d19adc94c2c25c943a257c87ee576c85246a6c81b0114c7c8a1f5c78112cdc756f300c751eb93c61d2f5ec61cb4a8c60fb460
  | 6, 16 => 0xff7d737efd76da79fd380cd7fd26d4acfc52c1b0fa80a179f94acfaef77be06df75d89f6f7560a7bf75143c9f7317530f61649e1f5dedc51f4dbffacf410ef6bf34e684ff1e4e72cf0e1a6f5efd3279aef502352ef1f5033ee58be30ee12c54dede1a710edd6d01dedb5bad5ecb5d572eb9cda82eb8ba8efeb412c1ee9a6c977e9153832e8a292d7e8332780e8319215e7f929fce756925fe707d935e6f82d98e641f2b6e6401d0ae634770ee61459bce5bc5d16e5735e44e4d6fbb7e39955eee373cd37e2913520e11d910ae08bcb3fe04b61d6e0075d55df530dcbdf444865def4a904dec38ac7de326f1bddaf5c46dc97cb96
  | 7, 0 => 0x4d4175504d064d104c75b6e04c05c35049fe583047e8d1504715e16046f3483046cf47e0451cc9a043d33b9041c8a42041660d70414a877040897420405c0820404861503ef618d03e0152903dc30aa03b92f8603afd08103ad58cf03a7026c0346c6ec0342ee7a0335143e0331cac6030e9c2002fbbdeb02e42d5302db817802d3625402d338cd02c57eb202a36d9d028e4848028c367e02828f6e0263fddc02463e470244bc380229321f020343d901dfe0b301c0cf2f01be086c019f51af0188bf720179613101387c5e012d94cb01271ba701189fc6010c7f3d0104396600fe21ef00eb434700d64fc30040134f00252651001c45a1001528ba0010041b
  | 7, 1 => 0x9646595095806c9095537f9094a91aa093db680093426e00931d26309309eed092d9a5f0918ed4008f88e9108e7c17a08d2a61808cb9ce108c012b30895d51908915f04088ec9d5088669570883b66b087d4564083591010828fed708147536080df7c008028ac807c6446507bfab4607a1618d07983db6078c515207852a5a07609fd4074e33b2072330e4071ebcc6070b6e270700687906d7851e06d133fa0694c235068d4b130682030e0674bcee0672c3e8065b88aa0634607c05e0f05005dba0bf05c6c8a205b8ad5a05b329cf05ab6a7705aa94bf05a43f9e0573298d0567fa510544cdf605406a460533fba60532d23705050e0104ddb57304d7a427
  | 7, 2 => 0xd4180e80d37803a0d2f75e70d1a20270d16ec7b0d152e4a0cd3e9650c98ae110c9328990c8fcf4b0c76b2fc0c7515ce0c2d1daa0c26e5a30c1b94cd0c11c00d0c0ce0890c0be1630bf1fbec0be15d200bd00f4f0bb355150bb25d320baeb4de0bab8a350ba8a9e60ba2b5cf0b9db11b0b9552ba0b70e1e80b66943c0b5d6d290b56d81a0b40be570b236e970b2284d00b0d46330af1588d0aea59960ad79ab60accc2510acc9fe20a75aa570a6e47250a61674a0a5db90d0a5222730a4b0a760a4a18090a49c2db0a3a77c00a38ebc80a3159330a2632930a200d4a0a1c88f40a0eeb570a05c5b70a01adfb09ca1cde09c81ff709bad19109a5801e098a34cd
  | 7, 3 => 0x1229b727122391de121c0e931218d9d31205328f11c9fc59119a20571194d57e11932b791158bc8d114bc14c1149f222112ec5f5112d3dbb1100bba210fbdde010c9a57610c7913810ae9f6f109959ad108cbea210873aff106c5f9a105e05d6104dd56b10494ce710391595101cf3100fe704c20fe3bfab0fd8b3870fd1d4910fb9c5eb0fb89c5c0fb172a50f9f8c4e0f88aeee0f7d0cdf0f52f7e70f4449ac0f232de10f203bde0f1d523d0ef2837c0ed4fd100ed4b88e0eabbbcd0e7b5b730e6bfd880e68f5ce0e61175a0e5a0b6a0e499dbe0e4719060dfa82c30dda1f680db8a9780db6ae630db3a33c0daeef0b0da44e150d8147990d58691d0d52fdb8
  | 7, 4 => 0x16c4ecbb16b0e23816b0be7416a0d74d169ad4dc168319a41682538b1674e95d166f10fc1656f99b161b6076161ad83315e3d4b915c5698315befc2915b8d2ee159e41e5158342ca157fbb2e156f2722156abd5e15665d4415653d68155737d015554fd015303b88152d86e314d1b9a314c25be714b3ce6e14a0a2d814916fcd147be17a146907d9144ddb3d143930801425a526140ddc32140640e713fda56313f695b113e9376613e81e5613d0d22a13c54b9e13b639f413b13c8e13ac2e7a138bc72e1383ce79137cb4c91345c7c51332ca0113315a4f13185e1512ff8dfd12ed65f812e4a74a1288b046128628ed1280b1f6123727b51231c29f122fef11
  | 7, 5 => 0x1c59b8491c54452b1c1695531c1160c61c0377111c02e4e51bfdbca71bf4b44a1bf318101bb8628c1ba9074c1ba028781b9b06e31b96e8611b8f4bc21b77905d1af0de741adb9ef91ac426e21a9a638c1a939d131a8dde0a1a76b50e1a67ed6b1a5f09bd1a5d57271a28899f1a2448241a190bd81a1851fd1a0397ba19f1274919ed676819d3606619bfab7f19b45c24198257a3195e48381957081119324a891929eff618f4e10a18b98c20186b8f5c185ae160184e84e3182077a417ec8ed517e0543f17bee38a17bd685317bc20f017a485a01783d36c1769b970176707ad175e3bd21747ce40173ca74e171bcf5d1718532a1714a0de16e93f8616ddbd62
  | 7, 6 => 0x2130611f212bd5322125b1672112506520fb4f1320e5768320e3556c20dc7ec920cb0c8a20bd10b420b14afe20a99be1208cb324208715aa20814bc4206d00e32059c65c2051b98a204cfb9c1ff8840e1fe54a321fc1b3651fa9b9161f90ec081f72fc451f2b4afe1ec8cee61ec8714f1ebc9cbe1eb1f0a11e9a33da1e85d81f1e82e74f1e6d8bf11e56cbc31e0058df1dd9276e1dd645d51dca328c1dc7c5df1daf8ff81daa88951da8f3b71da1c6791d828b091d714dfe1d6fd3dd1d4831531d3526381d1a31a91d0839f91cfe81b51cd264771cc80f721cbe09f11cbc6c011cb356241ca711891ca1fc5c1c9385c61c92c2ce1c92106b1c7f660e1c6ef042
  | 7, 7 => 0x27bf8f032794709c27872db92773e486273fec70273c4f3c2739c3052730f4cd2726dd4726d06c1026c8b5c626bbad5026b60929269d0485267168262663c3e126385dd62608ac4425c5372925a2fee7259918d0258c53cd257d279f25720095256512812563fe1925613c15255eaa502549209624d5ba0324cb8b5524ca727024c4815c24aa4e392466b75c242a74e02422aaa323e95a4623dff6a623bebf2123a4806d2371f15e236e490a235dd3e723450ca423439c882343251b23304577232fdfb723219c8522eebb1f22b0f35f22a39c5a229710762261afbb221bd691220e8aa621f0ebfc21d6d25821c06e8b219c694a21677a512161cccc213fe88e
  | 7, 8 => 0x2d48cd4d2cfd4cb22cc710002cc6b4a22ca9b9262ca863242ca651be2ca409f32c87d0ef2c8637172c7c11932c60eef42c56f4bc2c2419fa2bfb4c212bc312f32b77caf02b6d142c2b6692a32b33ca0b2b27727f2b18b8892b112ef82b08aee72aff1c0f2afbe5a92ae3339f2ad1ccd52aca669f2ac5b9242abf74ef2a8f35402a71985b2a6a8d172a5f79ad2a5a95a02a3e986229ff93fd29fa197129ebfa5729ebd86a29c9501129bfe79b29b7a5ed297400f8296a6fd92959a0af293c0fd52920d6ee28e07b2128d0eb4928cc0ea028acf73c28a5bcb4289d79c2289b7f93289b6973289037b82885da4d28708577285080302841347c281da14c27c003a9
  | 7, 9 => 0x32c2068732c1423a326f6bb332681bf43244612c31f3ad7631da1a7e31c427d73191955b318e383a316df46d315de65d31411d09312efe5b3107d3ae30ec4ec230dac11430da716d30c9794130a94148308f3f3f308ead5a308b8d4b307c5741306461c7304644a53044b910302f8f99302c87ea302a0ae3301c9a442ff39f242ff0c8502fcef3112faa7f832fa726f72fa0d4092f9ebac62f953ec82f7e31ac2f7c7bea2f3d7c162f33f4072f27ccae2ef501342eed69452ee11b4d2ee0625e2ed106232e80ed852e7580902e56b2672e46958b2e2cb24b2e1d68462e1add622e19b6e22e11824d2dfd8d012dea309e2dca65fb2da2fbfc2d7932f72d6782ad
  | 7, 10 => 0x38879a07387cf53238495668382d8f77380acf453805db1037f723b837bb3b2837b2cada374100aa37223166371fff3136e5af4c36d5091236d40a5d36d1397b36bba0ba368845d536817d7635fccdd635d192ad35ac22d835907712358f846f35895b043574f688356d3bf9356cf1f33564cd08354c0f9d353b912135389f973509393735043b223502d30834c8134534bd92e334b3dda734b1b4a734aeaf2434986d8f348ee9a334647388345c4899342730a5340c055d340559ee3403b3df340164af33f8bf9833f8b6f933c0d8fd33b8069c33b3dc6c33addc96337098c033641e9c3357dd2733513a60332ff082332ee49d3309ff4532f5b1f632c69f34
  | 7, 11 => 0x3da22b0c3d82fb2c3d65748f3d5edcee3d4d45463d43831d3d35d18c3cfa499c3ceaa2313cdd86b93cc1d84a3cc117773cb7623b3cae1e923ca233863c92bba03c83af333c7eb0e93c771e663c6d2fe13c5fea2a3c05e1c63bd23dc43bcc4b8e3bbb8b303ba453603b9f59253b96b56b3b9622c53b901f663b8ce1873b6671ed3b62a3043b33f5c33b22fa393b1fa0fa3b1437703aefec363aca73853ac456db3a9deb413a9cdd1a3a99cd023a987e5d3a8927f03a78ee1a3a6372fa3a46f6ad3a3663393a1fbb5339bb472c39ad638a39639f4c395f96ae393fefff393f1804390d0b5438f9f1d038f9c94538e99df938df448338de45a838c12eb93897499a
  | 7, 12 => 0x43cfd02243bdd247439e382e4357527d43546aa643512912433fa33f42c7653f42b870d042a5c7fd4266f78e422b496e4222f01b41ff453e41c3487d419ab8da4197cdb1417c5d42417ae7e74173da3e41588a444133cc20411b3e6b40fd5c8940e6327b40e06b1a40bd4a3540ba3bb340b7d67f40b5435c40b04b79409f8ab440811af0403aa2ec400b15323fdd96333fd81e2b3fcfecc43fc6f07c3fbcee743f9fabee3f9db4ec3f6527fd3f633f803f12e7d53ef2c9303eecfcd43ee60e733eadf8b13e51fe3b3e41d5433e40e1993e4085f23e2548743e24e9a83e22f7d83e209aba3e118dd93e0ec8b53e066e433de6cc3b3dccbcab3dc8296e3dc73351
  | 7, 13 => 0x4aac3dc34a632e214a4cd7ba4a4cbebc49f1948249d837ae49cb1fe649c58c3f49b6faac499b5245498b03c6498aeb90495faea7492e513d48be36e948ae4b2648a30f48489e7dbe488b4d574860daab4831b49d4816b5764804f0f947ef23c547e7fb0b47e56217479295b9478cd288472615a1471f505446da305e46da15bd46d9577146b676c446b17d4546b0993046a5aa934658d755462698db45d63c9845cd2be045b5059c45a4de7d459ded534591ff1b457ce1024566213445661be6453f38bf452bb7f645256a4c451526ee44e3171544d0438444aae8624488eff644841ad04477af8f4470b47544637b7c44462f2144333198441fad5c43e12dec
  | 7, 14 => 0x51db4f1a51cea8ce51ba44bf518fb9a9514047fd513f899f510f80e650fc017750c1bb7d50af841c508168075047ce895047705c50429db5500d7a31500cce505008758d4fce10db4fcde3704fbcef414f68bd364f47ef4c4f2d2da44f1775264ee29ddf4eced7124ebdb7684e5aaf8b4e491bfe4e3c11704e31041e4e2ff7f04e10be834defa2b84def43ed4dd9ec3c4d677ab94d61514e4d5415874d3736704d2f3c8a4d194e6b4cfebf194ce69ba94cdb51174cae6cf64ca0b7c64c9d082d4c7de44c4c74d9df4c1021324bfbeabe4bf1bf454bb6a0f34bafb81c4b9779ef4b8b4c2a4b5a26174b550f714b4480574b2460544ae809a44ac781234aacdde3
  | 7, 15 => 0x56415b8a563d6c9d563a36375638135156337c84562ecd4155f8209255f262bd55e7a0d655d43d0555ca845455c913fe5593c9de5593c31055825803557784d655689785555672e1554860d655440dc2553eb09b55073dee54c9caa654b57d03548fcd22548e179a548cc5b55477e0bf54617bf9545e03ba545cd27954566bc654552b865442b9e7540b553a53f8e5f453c5cb0d539fb7ea539e25065396465d538ed0be53878570537f76e6537c49aa5359b3fb533d603a532862f053272c7c5321ec1752e515da52bc8da352b2351452afc25752996d675291c63752857735527acc665270ec6c526f455b526918bb525ccee85250435052368d0151e1ba97
  | 7, 16 => 0x5bcd8fcd5bbd4f985bb3a9b85b799ad45b791fcb5b4c7f215b3f96d95b3c93485b212d615b1b4a615b04eb6c5b00cc495af14ec55aef23a75ad097475a9cf1fb5a7c05d15a69bac65a5f46385a3cffa55a1effc55a06035559cb464e595711a15943b16559166efa58f9f4ac58ec85ee58e3a88858cb7be458b5a95e58acce9758a5bb28589f243d5896b7bc58871ddb58814a3c5874c9ef58612ef158558d3658224c15580aba2257f84be757db40a857d412c657a0789d578e79015789f01b578258d0576b379d574c84345735f67a571af9ba5710d06856fb2fd856f5ae6e56d3c25556cabbf056ac910056a9ce685679d043566c76805668364256590b95
  | 7, 17 => 0x6438425e63d45e7463d1e19963634274632afeaa62b4f35b628562b1627d29de6262777d62626a1b624a5f7562415fa3623567bb622d0e09621549f261d9161e61c69d91616dfee361597ca76144815f60d6c195609ba710605ea918605c2bfe60548533603fd012602ebcf1602bde886016a8c96013f455600e0d0060078b9c5fced2ec5fb61dce5f83829a5f66e6445f3975ba5f16df6a5f0fe0325f00935f5ee799845eb14dbb5e88f3ec5e86d97f5e8670c95e7b8a525e7afffb5e6d15f35e2b0c335e1f89135e1f58e85e186b815e0044cb5de69a595db7a25f5d995c535d42352f5d1815015d05a0265d017f515cc7a5405c4850ef5c4617e25c2c90b2
  | 7, 18 => 0x6a7bb2e16a75398c6a5db3226a578aeb6a3a5f1d6a38ec4f6a2f9d6769c1909169be6e3d69a77bb769904ec9698f8f776986c1e16986998d6948762e6940c098693c5b7b68ff83c268e6a22a68e6746468e057d568ddca6368d02e2b68adb539689777d8688c5c7268377a7467f8c41b67e36ec267c3a34567bd3c8767a62199679b211f679a9a756793ee466793dcd067767087675c99666742a7d3673d759c6722ad00670425a966f87fdc66d20b1166c18c79668c7880667cc29c6678e4496658320f664bccff6625159d6608fa686608c41365dd7ad3659ce0e7656b230a6526b9a2652273bc6506604864ef0a7e64c0e55664b7656c6483cd4064499c76
  | 7, 19 => 0x7191dec97178456271541dde713d5d897101265370e8ab9670e3dc6970d110677098f8c17084376f70827fab707dcbb8707653cd701734246fec830e6fd9346f6fc2e2136f9250e46f6e8d686f508a4a6f43ea976f36b6b86efc04706edf7c9c6ecf3bf56eac48236e6656486e42516e6e22d0096e1562e76e05b5cd6df0fec26d87aff76d7663b46cfd717f6cd730016cd1684b6cc215b56cb4bf456cb455396c96dad26c9372ab6c81d66a6c7197d26c649cd26c55ce416c4a4ff06c383a706c0ecbaf6bee9c076bb6c94b6bb38dc86bad69396ba70ca76b9d21576b824ec16b66c7086b504f2a6b38a08c6afb3f026aefe1a56ad97ffd6ad963c86ac0491a
  | 7, 20 => 0x7879d86178740b527862d6897860e6397806e96477e1c31777d231ef77cbd18277c666a777bda0e77763250377540ede772c349e76fe0e0e76e3013076c4236e76a6eed2769d94c276883f0f7669dadc75f001ec75ec322d75bec1207581b5ae7579e848755e16317537454074f44fdf74e4177e74d9cfda74a7de20745b7d8974391d8f7413256c7412504373f750a373e4978d73b7125c73964a89739446207372295073545ea87348088d732cb95172d87a3472d445e972c7a5f272bc21e472b32e9c72a64171729b2e077293407a72800926727f3775727e079d7278be207233e9a871ece1b871ebea7c71cfa26f71cee00e71bccea571afb55271aaa04f
  | 7, 21 => 0x8077f719806d4965806943d1803070bd8015343d8013c5f67fe5b2e27f4a638f7f4922517f2ae24b7f1a8fd67eeda02d7eed37017eb814087eb5102b7e9e811e7e6b005c7e37c5be7e0be7d77de629e77ddb6c327db0481d7da6eaa77d87c3987d6e9ad67d42df457d22d1117cd3c63a7cb55eb97ca79f477ca027e27c9f7e7c7c3f68397c355bb07c1ebfe47bde17317bd8a2127bb3936c7bac4d1a7b92a5e47b50240a7b3657e27b32e8af7b2874407afac6a87ac3e1087a9eb29b7a9173177a8096417a451b037a02aabd79a9a8c7799ec6d3799b0f3d7999a7987976ef16796641d978ec302a78ebe05e78d8d13c789e7b0c788c2ff57887bc0378823c8a
  | 7, 22 => 0x8869664f8833f55187f2185f87e29fff87db306f87d8506687c93d7087bac33d879112a48778745f875b92a9874a584a8746437a870c485c86e6c53d86d960d486d5be9386bb989c8687ba568677bf30865f7def86355d73861a5c81860c2be685ddac1785c3ded685bbaa0485b3ccb185b1d8b385ae6d3f8577d88585721f6a85437c808515b8cd84dd20f184cdc56e84c8f40284b77d6d84b1beab8453f5e783facee083e19bc583cbd3c083b377ea83b31a7d8342e145833dca228308306483079e278302b3d682c9e5be829f101481a29664819b4b0881975c238147aab08130b34b8119fa0280e3c6c680de33ee80db4ead80d3e75480ceed0080cb620e
  | 7, 23 => 0x8ff3586c8fccc2048facd3798fa3c7cc8f8b65ae8f7bf8f38f533e868f4ddcde8f3647458f2f8aec8f295bc48f215ec08f088a868efac92c8ed6728c8ed3aa658ec7b0ec8ec351418ead3fb68e9a3b428e95d4808e5c42998e4b49138e2a00f88e032ec18dff31bb8db72a9c8d9225708d8425078d7aed198cd297818ccad26d8cb5433f8c9fdcc18c5fd6378bf682a68be58ad68be3e6828bd6858c8b99d0bb8b6d2c9d8b59fba28b51c3df8b414eb68b34a47b8afce0bc8addff2e8ac1d3288aa94f158a7535398a22a43e8a224c288a1656d289dcda8889d0fe8389cf4ea78997b8878952d7948944bb88893198eb89148cd388c8f86088b6d63c88a143d8
  | 7, 24 => 0x9767597b975793bd9747c874972d529c96fce5c696d72ef996c0436c9677bd2a964ecda7964c72dd96305e1095feb81b959ee8589595db79957a9ecf956b6c6c95546bd0954d6df6954a07bc95225003951f691794f0f1fb94e8795694acc9529493f2d89492ddb29489f60f94726a86942d0a4994279e19941f45fe940b25729400e2b093da0a2093d56e6b93a54b62934f2dc49323bdfe932320f492f9ae4292dc81ee92c8c63892acd3a99274a528923924e7922628d2920b519791d7069f91d39d7891c36b4c9180cfe59132eb82910d719d90eb9e8f90ccfe8890ca81e490aa020d909436919078869d906534869061903f90312b6290211671900e35ef
  | 7, 25 => 0xa0f982e0a0e18795a0ca5129a07d0caea0522798a028cb9c9fa3366c9f9e1ee29f9a99c99f6c35d39f56ae149f0c24059ed42a8b9e7b41be9e60f45a9e5912e49e4ff7719e33d4ec9e2dbe589e08b2919dfb40999deb9d439de491ff9dd97e959da9a9399d4055a89d3f16bb9d3e8f329d3df8079d185a189d14bd429cee05e09cebfdea9ce503cd9ca61f269c4613889c44bee19c31e4e49c26fc249c0635639bea9eb89bca85189ba8ca2e9b2dce579b2a611f9b0e75849b0132a19af3a5179aeb76b19ae77c9a9a9d4eb79a78a26b9a5e5fd59a56ee569972845b995d02aa9922047598f5fe4c98c6cc9598a419709897bb259811ba8397941ecf9781008d
  | 7, 26 => 0xab8b1150aaf7e2b6aad24ca0aacb7f58aa6547cdaa0163e3a99b215ea9851227a927f774a8fd293da8cd2faea8aceb64a8948f16a888922ba862bd1da84a90f6a843d86da84135a5a7df1306a7a3eba2a721479da7153f15a70d7892a70aed3fa697cd48a6964205a672bf8ba640a41ca6375980a5ef21d7a5dd0329a593fad9a56dc7a2a56961e6a54213c6a51841d6a4f18a74a4d4300ea4d35194a4c294cea4a067c7a451de7ea4484375a43fb11da42a80b8a4234630a3de66afa3d1a40ca3b74bbea3a86329a32d150fa31cb54da30f43b0a304b735a2fae475a2a0d34ba2785d63a24ca910a2428056a23a90c6a1f4e361a19ac5dda14856ffa116a24c
  | 7, 27 => 0xb4122ae2b40a363cb3fa7eaeb3c24a54b3842a74b341a868b2f35618b2a359d7b2a00218b275c1e6b2069b61b1e016edb1af7eb6b1a60c98b18b2529b158ad0fb14a7c74b104e717b0ecb274b0e236f3b0c810ccb0c74a2eb0bd8805b0b06ff8b086c2b3b0458977b044ba39b03f37aab03b1c5fb03a9b5bb0136c1fb00c731fafc692dbafbbda67af81c9c5af7e5c2daf3e8548af2bc6ccaf22a460af196d51aeec9bcaaee9412baedbeef0aeb8f7e5ae8e3c58ae8466bdae49084eae448bcfae44786dae08364cadf473f8adcd7a96adcd0e94adb0dd5dad81abe0ad4fb26fad3d93c1ad1aed5facdda434aca46ad4aca39ab9ac584a90ac0f0be6abf9e0bd
  | 7, 28 => 0xbf1a8222bf1361a9bed1f422bdbc8780bdb59ca2bda2ea98bcff855dbcc92f26bca4c4f0bc885194bc43a405bc1d1430bbe6e79bbbdea910bb76e259bb5f66ffbb513664bb067030bb047345bae78f97ba506113ba3a7919ba11faf3ba0bd188b9fb3ed2b9f6f76eb9cec865b96455b7b93a9098b91f90c3b8e01286b8b93da7b89f0619b88ec8b7b802dc33b7fafb32b7f96484b7eab95db7c03409b7bc432ab7a54ad1b79ae05fb7794bf6b749d50ab731e415b72f4b60b6cf96beb6c85317b68d3f41b66db2f5b657f013b5df9bc7b5b930d7b5b461f1b59cf503b58c339ab57154edb54a1540b533f09fb51da41cb4d28f2cb488f14ab4603763b448d8a7
  | 7, 29 => 0xcb3a78bdcae24f8acad8ea57cad7f953cac05273ca94fea2ca08f644ca011952c9fb379ac98e47ffc976101fc972257ac96fe6b4c94318e6c93615f1c91fbe5dc8e2cba9c8c9026fc87c4895c82a4e78c802f5cdc7b9162ac7b58e37c72a8082c708d5a6c6faa50bc6607e11c65854a2c62c8e1bc5f87b2fc5e68d3dc5dbc5b7c5a7e8ddc524134fc4e571b1c4bdf1fbc3e97801c3e22da4c38bd864c35a0575c2d474bfc2c6e57ec2157f87c20f561cc1fec366c1fd94bec1f89e37c18ac36bc124aa0ac0df4715c0c3705dc0b58cbbc0aa5d7fc0a94172c088584ac04efcebc026c9e4c0222c96bff74d00bff60ab6bfd73578bfbb18e8bfb0bb14bf8fc338
  | 7, 30 => 0xd9749860d971c8c6d916e5cfd8ed43cdd8d63aa6d8b7b395d8316a54d80abb2ad7d7b214d7899138d73f0427d719f753d6f1bbdfd6c8ee69d69eb6ddd5cb0e6fd594f5cbd5443201d4cbda4fd466f399d42939e3d3eac63ed3d3e2c2d3cbe778d3c51035d3a8e0f7d36d52f2d35d4250d338bdb8d336892ed2e2b363d2d4b27bd2b37aa2d28e4c17d24ac501d205b6aad1dca0f5d1cce4d6d1bac628d1b1b30ed17fd6a4d175aa0ed1563e9cd0eed897d07fa50ed00843b7cf8adf10cf8a526acf2e0516cf249d9acee27a34ced1b316ce07748ecdfbffc3cdc8ba32cdaeeba2cda89e8dcd43454dcd3b7bfbcd18a10acc2a050dcb9fc35fcb9f0c58cb69ce5e
  | 7, 31 => 0xe604fcffe5e1b3ece55176fce53549fbe529538ce50d18f3e50bc1f0e4966ad9e48f5f95e47b2b3be46bd641e3764d97e30c55cce2fe9cfee2c0314fe2b96760e29557f5e283c095e27b5cc0e2178fcee1d5d790e1c39079e1b9431ae1a3dc52e173acfee12ddecce0e837d8e0addcd6e07f22d5e0500651e03bd2b0e010dfbae002af1fdf138139def54073dea4ce9ede8ede08de4dbcd2de2e2f83ddde2f58ddb228ecdda6c4c1dd2587bbdd09945fdd076004dce3a4a2dce195a4dc15be7adc06615adc054a56dbebff0fdbaaaeb5db73afb5dae3d806dad14fd0dabfe321dabcacbbdab6ff36da803c01da753f05da6a175ada61dd2cd9b89b17d982c8fb
  | 7, 32 => 0xf7c43d1bf79cbb55f75b3d8ef75143c9f75095bbf6f4507cf6a9cb55f61649e1f60f6f16f58b4dbcf54a0a26f4d2a7daf4a1f9dcf46969daf41c0488f3bb6f76f37209e4f24bc4f4f205c88bf1d27860f1448c39f1249f18f100029ef0ba83bff07522b8f025679cef57b8faef0bac81ee9c6db8ee6efb64ee12c54ded2d3eceecde4c59ecbae705ec9a04c0ec99ef6dec6e369fec65e546ec01c0ebeb94bda0eb406b8feb1daaa6eb0226c4eb00fb13eadc87a5ea6a2fdcea0c4999e9a4ea40e9430aa7e935373ae8e13f4fe854581de7f62c92e7e40de4e7deeac6e7bd6f55e74840b9e73402fbe71705cde70827ede67c845ee669c3c7e6318b73e61c5f1f
  | 7, 33 => 0xffff0634ff58e3f3ff4da10aff4a5af6fee319e4fe82066dfe7e7e7afd87d69ffcbd4b15fcb0afc1fc615586fc02cecffc019be2faf397f8fab21684fab0dfb1fa01bf3ef9f2d9eef98630cef9502422f92dd199f8fbfd03f8806e93f8037aa5
  | 8, 0 => 0x147387c8144456111439cce413ec0a33133606d9131d3b5412d88d1712b5374512a036a6126ac74e122bc8a911f546a611c9fc59116093e110eee49c109989db108a8de8106602d20f88aeee0f1c517e0ed133ec0eccb7400eb2ba8a0db6ae630d31a8270d2c2e290cf6d6570cda57470cd29d6b0cc838990c5bdf350c11c00d0c041eab0bedd9ed0b8bbf6b0b203b970b15b6280a5133e109efeca509c8d28f097037230907828d08cb2a3508719fb80801277907a389060790ca2a07852a5a07695452075d3abb07540f0806d33f740626d89105a02dba0499b2c10426a5410346c6ec0327c54502f5fddb02c7e1c60253480f020fff7e011dc737002f4827
  | 8, 1 => 0x280d857f27d93e0027a4a97827928aca27819342268e2ccc25e008592563fe1924ba3ed6249d63ef24923197248349f2244d7067242a74e023d4986c23937e852358f6eb22b3913a2238b79e2232fccd21d460ea21b44742214b274120bd10b4204508b51f96edc61f505e561f28e87e1e21c84f1dbf2e791d43fbd41d42c60e1d22f2e51cc1ea541c7f660e1ad3e37a1a52295d1a51558f1a3039c419edd2a919b15e681983ef5b19728323196926bf19570811194eea6e18bc18ae18b98c20189246be186b8f5c17c2485d17c0281517a485a0178028051742223f174164871703b38d16c885cc169f5cd9167ebc1d161ad833155b070714f312d4147be17a
  | 8, 2 => 0x482cc71147aec13b46e757da465f78f845d1eda1455fb1d04541e848452bb7f644efaef6449d41de448b584243cc419642ed440f42de074342a809fe41cd32dd41a234a6417604ab411da5b740b9cff8409e34a43f643da43f521ef63f1911403ef2c9303eb72f933e51fe3b3e22f7d83d9f9c853d9cd9ed3d88f5423d7b1e3a3d0bb5b13d084ce73ce83b323c79d3023c5cd0913ba453603b6b92a3392a1219386dc6753860df7e380b1a5e375c328c368f6cac358f846f3578c84e33e83ed833833edf33549545327c9e7a3263f9b830b17a1b307f0a6530797d6f2f21b87a2d7c3bfb2d6782ad2c33b3742b7a0cc62ad2a9b42aa950482a5066c5292e66d9
  | 8, 3 => 0x61318505611f665760f5b64260bf4dc96091d258604bbc7e6013f4555fecffb25f938c875f6ce3e65ebd6c475e471a635d017f515c6c86d75c5597f65c0fa18f5bf8a09c5b8a9b545b7badac5a9a33625a910ab5595bb8d458871ddb58652e3d56cdce4e563a36375619d07f55fdc57d552f3dc75516b86d53fc1e2653e9ff7853d94335532b31af5325690852377d0751bfab7251a2f1b5516466395123e0195111b38450c1bb7d509cfade5046c4424fed6a864fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4ed13bb34e31041e4d2f3c8a4d26bb934be20cd84b43cfa04a93910d4a258bc54a0c99e049dfd61949c137dd4937a4af490e14d748be36e9
  | 8, 4 => 0x7b4367897af98ef17ac297f57a7938dc79ff8fe979fc07f67985c09778ba6f2e77cbd182779b444e76e1ad9c76cf8eee76b73a4776abcfae7673e45e75b7bbb075a337077596bf2d759045d8751d0c7d742c1b0373f742fa739f2b3972f58c2c70e422b0700149d46fef2b266e3ca8b56d42739e6d16df326ce0bd3b6c8cdfa26bf88c416bf5ec266be3cd786bd02c766aeac5db6ad542766a866f276a314b076999900369904ec96952e2d9690b81846874221a684ad96a67e36ec2679e3ab86722ad0067108e52664a2e4d655e0be164bb1a68644d15206438425e63ff7f4763e020e463ce0236630363cc6285b169621b7fc5620d6f8d61b0ce8d619f6a45
  | 8, 5 => 0x9bea8a5f9b0e75849b0132a19a80d3c499d4553f991cda3d98a7fe4397de4ccf977c745d97181da996f519d9964fc4fc95f96264958aec45956af0e49542aab194dbd1b493080b4c9301e1e192bd460992427637911bcb619094369190761323903af60b902d5b0c8ff96af68faa1b9f8f95124e8f8b65ae8f66a91b8f0252678cb80d3c8ca877188c53b6888b9a7c8c8b3625d88ac1d3288a3f96dd89941c6688c3fb8588a3b6dc8899f1fd87a84624877f470c8726336285a3bc0f857f377784d2c17584d0ab2d83b31a7d836cb1a68302b3d6813745fe8130b34b8112770580b185227fbb0c1d7f82a65d7f1e4fa97ed5e67c7e67abc27e2a903d7b7c8fb0
  | 8, 6 => 0xcde6a237cddc3d11cd79adfbcca5cfb7cacb121cca94fea2c9ad816cc98e47ffc972257ac629c73fc5164b1ec43bc065c18ac36bc169a7a0c0a94172c060a091c016ba9bbff74d00bebd2cbbbd95ab3dbc1d1430ba2b822db9a45e1db981579cb800f691b749d50ab0b62913b03b1c5fb0316723afabcd08af359018ad70b361acd99b96aba98afba906a98fa8fdcabba8f48ae1a7de7870a7420870a6ea9da8a61c3eeda5ef21d7a5dd0329a5c5513da4e7f955a451de4ea42a80b8a4234630a3bebdf8a304b735a2729855a26835d3a203df1fa184c90da0e18795a0bdc985a04f7c219df24a1a9deb9d439ddb52d89dd97e959cf9c3bc9cee05e09c26fc24
  | 8, 7 => 0xff89d50dfeceb7ccf92dd199f8ec2452f6b22f67f6b00b97f6a010b9f63e7977f5b49804f4ed8e48f46969daf3c7c4c5f029aa86ee18b783ec663512ebf3dd49eb7d2b56eb6b0ca8eb406b8feace13c6e9b88a37e95ac8b5e892c0b4e6527f1ce5f93c5de5856fa9e5685c65e5563db7e50d18f3e3a3bb46e27df1c3e07b3ab3e042b81dde2570bcddce86eedabcacbbdab6ff36da067d68d916e5cfd58f793dd48d31c6d4034cd6d3f99519d3f12e28d2b37aa2d23eabb7d175aa0ed118e234d0bc3a17ceb7c1d8
  | 9, 0 => 0xc43bc065c0a94172a0e187958ff96af68302b3d64e31041e44efaef6448b58423d084ce7196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x20000000000400000000040002402901800000000300000000004000000000c0021209100800000000328a86a186060000000002000000000643541430c04000000000e0004909203000000000236504414c14000000001c00421092030001c209018000a4348140084a10406000000000300212011008010902880c0086804412000000000600000000008000000003a0a6aa086060000000004
  | 5, 1 => 0x1000000000180000000019414350c30100000000010000000003400000000180000000007000000000180000000014000000000800029052010000c02901800000000080000000000000000000a00000000078000000001c000000000800000000020000000007000000000100064a104070950508309a0a128418480000000038000000000f01355003030000a051018010d00882400000000040000000004
  | 5, 2 => 0x484901800c942480c000000000e0003908203000000000380000000030000000001e0000000005000000000580000000034000921840b09505083090000000003800000000100000000004000000000c000000000280000000018000708240a000190d209a2a1a8618280000000004000720a4020000000010000000000100000000028000000000e0000000002a0a1a8618180000000030000000000e0520449301
  | 5, 3 => 0x286a8286180d0509420c140000000004000000000200000000038004101881400012124070125500309c6a0080980800000000440007210406000000000c00014209028004104881400000000080000000002000000000100000000000000721a40a000290d2050000c869048000000001c0000000012000000000486a8286180800c921080c00000000040000000004
  | 6, 0 => 0x484901800c942480c008680440200501092090001c401018000000000400a021a402000000000c000000000600006048804000000000e0000000001000000000780000000030000000001a000000000c0000000006000000000300000000018000000000f0000000001800000000300005024412003241220300202051028000000003c000b19240600008122030028a8610480000000010000000001c0032412203
  | 6, 1 => 0x146490180006404804000000001a00505082090000000001000000000300000000008004340220500000000060000000000c000002420a000000000c002908090480000000030000921a406000000000c00000840818000000003c0000000024000000000a00000000078000602880c0000000018000000000c00000000078000e10481400a0a10406000000000e00000000020000000001c0005218412000000000c
  | 6, 2 => 0x60010900880c000000001e000080e2010001c809028000000003c000000001800434022050000000006001050488140000000004000000000c0000000006000000000380000000018000000000b002928610080000000030000000001e00424122090001c0110180000000004008480c406000000000500000000038000000001c0009004412000000000300212091018000000003c0000000014000480a201
  | 6, 3 => 0x2120910280000000010000000000400000000070000000002000004304140000000008000000000700000000038000a42480c0000210212000000000c00000000028000000003c0000000018000000000c000000000780000000038000000001e000000000600000000010000000003000a02124120025012209000240110180000000008008681440600000000050018a0910280145430804000000000e0003805203
  | 6, 4 => 0x298829048000202880c0001082402003140a205000140910480000000008000000001800000000010001c209048014042481400000000180000000000000000000680002314814000900440a004200e2090000c09102800000000300007024412000000000300000000078000000003c008281440a005010d20100192011048000e42080c000000000e000000000c000000000100140424814000000001e000000000c
  | 6, 5 => 0x20000e42480c008400c4120000000003000000000080144434814000000000a000000000900000000060000000003c000020820a003550820300210071048000a0388240000000006000000000f000140110480002018814000000000c000480a20100000000060000000003c004290240200521052030000000003800020488140003218406000000000f00082091028010942080c0000000000000000000c
  | 6, 6 => 0x2100310480000000010000000000a00028c9209000000000100000000030000500c40a000080a2050028286100800000000300000000016000000000400000000018000a1048168284a1060a004140e20300000000030000a04880c006480440600000000010001c849018000a43482400000000120032509203001aa8410480000000014000500440a004350c20100000000078000e028824000000000e0000000004
  | 6, 7 => 0x10a07101800064148140082804406004500a203000000000780109420824008480440600425082010028084904d0509420c24000321a412000380520300000000048014142080c0084824402000000000c0028a86100800c90488240000000004000000000400004849018014543080c00000000060025504203000000000180000000030000501c40a00324022030021a861048000000000c0000000018000000e101
  | 6, 8 => 0x68008432480c000000000c000390820100000000078000000001c0000000022000000000c0001484901801140288140000000018000000000c0028886902800120388068284a1060a000000000000000000010000000000c000000001800155002090001c20902801050088040000000018000000000f0000000001800810188040000000018000480a20900000000028000000001c0003102406000000000f
  | 6, 9 => 0x60010140080c000000000c00018412050010a0910180012038804008080c40a000000000a00000000058000000001c00000000180035504209001aa841018000000003c008421240a0000000005000000000600000000030000000000a00515082090000000006000000000080000000018000000000a001920910080109018804000110a406000000000b00000000018000000002800a4a184060042402205
  | 6, 10 => 0x20000001440c000000000c000000000c00000000078000000003c000000001e000390020300000000060000042040c0007004402005150820500000000038000000003000a6a0040200038c52010000000004800000000300086804402000381220100024209018000000001c000000000e004140220900000000030010d00882400000000020001802205000140910480000000044000921a4060000000000
  | 6, 11 => 0x192011028000000003e8286a186020000000003a0a1a861808000a0388140005082406000000000c002828610180000000030000000000e004340e2050002407100800000000300009004406000000000c0021a05101800000000100084824406000000000b002120310080000000014000000000800000000020000c011048010500882400a221a402000000000100290829008000000001000a0a0840a0025500209
  | 6, 12 => 0x2001404348040007004406000000000f0029080902800000000340000000018003550820900000000078000e01881400090924020003812203000000000280000000038004aa08406004240220300212841048010942080e8286a1860200000000010000000006000000000080000000006003250920300000000020000000000c000000000e000000000c00202091008009404880c0009014407414350c301
  | 6, 13 => 0x7001454308040001024406000000000c00000000060000a01881400000000040003905205000000000200101038804008a01c40200355042030000000006000d540080c000000000e000000000c0029286101800000000040084a1040a0030406205002120910180006038824008600c402005150020100024849018010942080c0086a18402000000000900014071028000e048814000908240a0000000001
  | 6, 14 => 0x24051018010942080c008682441200029092030000000001800000000340000000002000190120100212051018000000003c008082440a000000000c00000000060000a1048140000000008004350c20300004031018010942081400a6a10402000000000f000000000600145420814000521a40a000000000c0000000006000490388040007014406005250020100000000028000041040c000000000a0004802209
  | 6, 15 => 0x212841028000000001c002090a402004250820300202051028000000004000a4a18402000000000200000000060000000003c000721240600018022010001c011018000000003000000000180000000002000000000600000000030008421240a00000000030000c829008000000003c000000001800521052030000000006000c100881400000000180010406203000240510180000000030000000000e0000000003
  | 6, 16 => 0x48010904880c000521240a0042402203000000000300141430804000000001e000380a20900192091018000000003c000000001c000000000c00014849018010804882400a0a10412003250920300000000078000e42480c000719240600320122030001c64901800000000300000000008000000000200000000060000000003c000000001800355002050028284101801014008140084a10406000000000c
  | 6, 17 => 0x70808004121480400a4a1840600000000110021284101800000000400000000024004340e20100000000060010501880c0000000018000000000e0021a8610080000104414006490a40600008c5205000000000480012204804006082440a0032481203001aa841028000a32480c000000000e00000000070020a091018010d03880c0084212406004241220300000000020000640080c000000001c0035504205
  | 6, 18 => 0x10207100800c9204804006081440a00000000040000000002000000000080007004412000000000c0001c011018000a41480c006aa104120000000007000000000050509420c140084824402002141220300014849018000a01880400000000180000000011a0a128418480015038804000000001e000000000c0001c0510280109008814000900a40600000000050000000006000000000300000000004000000000e
  | 6, 19 => 0x60008421480c008481c40200000000000000000007000150388040084a104060000000007a0a12841828010842480c0084a10406000000000700000000010000000003c0000000008000000000d00000000060000a01480c000000000200000000030000000002000000000440000000008000000000c0000000001800004004240084a10412000000000f00000000078000604881400000000180004841205
  | 6, 20 => 0x60010104880c000000000e000000000d000000000100000434414000000000a000000000f0001c849018000a42480c000000000a00000000040000009084800000000300000000008000000000f00024011008000000003000a420a406000000000200000000018014143080400000000080000000002000000000380000000014000000001800028412050029286104800000000300062814402000000000c
  | 6, 21 => 0x8000640082400052024060003812203000000000600006434804002aa00406000480e209002180910080000000038000000000a0000000002002120310180000000030000101c406000480a20300000000070000e42480c0000000018000000000c0001c849008000000000800000000120042109203000000000700006434814000000000200000000020000c011018000000000800072004120000000007
  | 6, 22 => 0x20a0910280140434804006aa1040600000000100001c051018000000000c0009004406005210520100000000078010c0388040000000004004041220100024031048000000001c0000000018000000000e00000000060000000003000a0a1040a000090920300000000070001200880e8286a18602000000000e000000000600000000014000000001200324022010000000006000000000300000000018001500a209
  | 6, 23 => 0x1c0910280101038804006480c40a004350c2010000000006000000000300000000002000000000100000000060000000001c000000001800008122010001c0910180000000024000000000e00425082030000000006000000000140007014406000280e203000000000600000000038000301440a000380620100280869008009404880c000000001c0000000004002808690080000000030000000000e0000000002
  | 6, 24 => 0x1c05102800000000280000000012004350c2050021a01102800000000300086a1840200434122050009201100d0509420c240084824406000000000400024011018000000003000072124060051508201001aa8410280000000008000000001e004140a2050000000001800000000100000000002000000000900000000038000000003000a4a18402000000000100000000010000202880c00000000180000000002
  | 6, 25 => 0x60000000001000a0a104060000000008000008408280000000018008681440a00000000040000000003800000000080000212206000000000f000000000600012028824000000000a000000000c0000000000001051048040001212406000000000a0028284100800d5400824000000001800000000040000000000800000000080000000014000000000600000000030000000000c000000000e0032509203
  | 6, 26 => 0x60000000001c000000000600000000010001c82904800c90488140007014406004350c2010000c869028000000003c004aa0840600000000040029286100800000000180000000004000000000700000000020000000000c006aa1040a004240e2050000c01101800000000140000024202000190d205002828610080104414814000000001e000000000f00000000050000e04880c0080a004060000000000
  | 6, 27 => 0x60000043442400000000140050508205000000000100000424404000301c402000000000c00280849028000000003000a2a1040a000000000c0000c8610080000000030000b1924060000000004000000000600000000030000900c40a00000000040001c0110280000000030000000001e000000000c0000000001800000000080000000018000000000c0000000001800c1018824000000000e0000000005
  | 6, 28 => 0x7800000000080064a12406005050c20900000000030000e02880c004aa0840a000000000c00000000080000000002400000000180043412205000000000600000000010000021820200000000040000000005801404348040000000002004240220100000000008000000003c0086a18406000000000f002020910480101008814000301440a000000000300000000070010d04880400000000200032509203
  | 6, 29 => 0x24051018000a04880c00a0a18402000000000f00000000020014943080c0009014406004240620500024051018010942080c0064a1a40600401012010000000000801090088040000000002000480e20100000860818000202880c0000000012005310520500000000018000a42480c0082814402005010d201000000000600041008824006a024402005110d20140882429808000000003c0000000018000000000f
  | 6, 30 => 0x21a861008000042440c000100c402000000000f0018a05102800000000080000000018000000000c000000000080000000038000101c412000090c201000000000780000000030000000001a000480a2030021a86100800c900880c000000001e000000000d0019201101800000000380064a12406000480a205000008008080000000030000000000a00515082050000000006000c504881400848244060000000005
  | 6, 31 => 0x1001454208040084a10412000000000a0001c01102800000000300001202402000000000d0021a861008000000000c000000001e0000104101000000000080000000014000000000c000000000c00000000060000a42480c006480c40a000000000c0000000001000000000300084a10406000000000100000000020000a0488140084212406000000000600000000060000243480c00000000060001802205
  | 6, 32 => 0x212841018000000003000000000180002806201000000000200141430804000000001f414250830500182051048000e048804000000001e00155002030001c84901800000000400000218202000000000c001aa841018010d048804000302440a0000000001000000000200000000010000000000200000000040000000006000c10488240084212406000000000c00000000010001242480400000000060000000005
  | 6, 33 => 0x490920300000000078000e42080c0000000004000000000c00000000008001203880c000000001e004500a2030000009080800000000040084212406000480a2030000c01101800d542080c00000000180000000000a0a1a86180801414308040000000018000010c10100000000060000000003c0009014406004250820300192849018000e0488240064192406000180a205
  | 7, 0 => 0x840818000002840c0000182202000010810500000030828000000001c00000000060000000001000000908480055028814000101440a0000080109000000708280000424414000021a202000000a10100000000030000043440c0000000014000000a109000002088280000018414000000000a0000109103000000708480000204404000001c206000000000e0001c051028000000003c000100c40a000000e109
  | 7, 1 => 0x1800000484240000182206000001210500000000018000001840c00000242020000109103000000000480000028424000000000800000000040000000001000001044140000000000000000000c000000000280000000030000000000a000010910900000000008000004840c004a02440600414412010000000002800004344240000212206000080a20300000000018000021040c006080c40a00000c9103
  | 7, 2 => 0x2828610080000414424000018a20200000061090000007082800004244240000024206000480a2010000c0110180000420414000001c202000000000b0000000003800000484040000024206000000000e00000000080000040440c008480c4060002812205000240510080000000018000000000e000000210100000070818000000000c006081441200048c5203000008288280000414414000001420a0000000004
  | 7, 3 => 0x2800000184140000024212000000001000000860848000042440c000000000a000010d1010002a0510280000028414000008220a000000000e0000000003800004244040000000002000480620300000000028000000003800a0a18402000480a20100000000060000e048824000001420a000000e10300000000028000e02880c000700c4060000000002000000308180012028804000021220a0000012103
  | 7, 4 => 0x48000042440c004280440a000000000c00000090828000041442400000000180000109105000000000200000000038000000c20a000010910300228071008001202881400002182020000108103000008288180000028424000110a402005050c2010000000001001010488040000024202000004110900000030828000000003c0000024206000010010500000000008000021440c00a2a1040a0000000009
  | 7, 5 => 0x7000c502880c000000420a0000081101000002088080000000010000001421200000c910300000000078000041441400000042060003881209000008488080000000014000000000c0000000003000000908080000000028000021a212000000000500000868828000002840c000000001c000000000900000000008010104882400000000060000000002001aa841048000004842400000242060000104103
  | 7, 6 => 0x28000e04880c0000000002000480a20900000050818000000003c00000000020004806209000000108180000000008000000001000001051010000c011018000e0288040000000004000000000300000000048000001840c0000000018000000000300000828828000000000c000002420200000000050000000001800000284140000218202000280e2010000000007800000000140000000018000000000d
  | 7, 7 => 0x2020710080000038404000000001c000000000c00000050818000001840c0000000012000000a1010000009084800000284240000000018000010d103000000908280000420414000019220600000851010000009082800000000100000000006000180a20300000820828000a038804000000000200000c91030000001082800004344140007014412000381220500000000028000000000800000242120000000005
  | 7, 8 => 0x90848000004840c0000000010000000e10900000608828000004840c000000000e0003806205000008408480000000040000000000a000000000700000070808001502880c0000014212004040a209000000908180006204824006aa1040a000000000c000004288480000000024006aa10406000000000c000008688280002424814000000c20a000000000700000000018000004840c0000000002000000000c
  | 7, 9 => 0x908280000048404000000001800000851010000000001800000000140000024202000000000f0028a841048000000003c000000c20a0000000001000000000300000048404000019220a00000c8103001920910080000000014000020a202000000000f000006088480000000030000000c20a000010d10900000628818000000000c0000000006000008510500000840828000042440c000000001e000000e103
  | 7, 10 => 0x40910280000304404000021220a000008010900000000060000e04880c0000000002000000a1050000000008000000000100000024206000000000100000070818010c018804000701440a0000041105000000000900000430404000001420a000380a203000000000080000028404000000421200038022030000062884800060288240000000016000010d109001aa84104800003144140084a104060000108109
  | 7, 11 => 0x84881800000000100000000018000000a1030000009080800000284240000000018000000000e000000000800000000004000000420a00000021030000009081800000000040000014206000001210100000090828000002840400000242060000000005000000108480000420414000001c2060000109101001928490180000000014000000c2060000085105000008488480000000030000700441200000c1105
  | 7, 12 => 0x48690280000000048000002420600000000090000084082800000000080000000002000000e10100000628828000000003c000000000e00038c92010000000003000000000380000000004000000000c00000860808001202880c000010a206003540a20900000848808000000001c006aa104060030412205000000508280000000008000001c202000000a10300000000030000002840c00000142120000000011
  | 7, 13 => 0x780000000014000000000a000080620900000000008000032440c0000082212000004110300000808808000002840c000001c206000000000500212091048000000003c000021220a00048022030000000004000000000040000000008000000000f0022a051028000e42080c0000014206004241220300000260808000000003c0000210202000000a1050000000001800004144140000000006000000e101
  | 7, 14 => 0x78000000001c000000001c00000000030000082880800000084040084a10412000000000f00000000038000000002c0000000012000010c10500000000070000042440c000000000200000121050001407104800d502880c0000218202000000000200000648848000000002c000000000a000000000f00000000008000a008814000001c20a000001210300000860818000e04881400070144060000109103
  | 7, 15 => 0x30828000a42480c000901c40200000c910300000848818000000001c0000000004000010810300000010848010800880c0000000018000000e10100000000028000032440c00000000080000109101000000508480000000024000001420a000010910500128091048000041040c000321a41200000000050000000003800000484140000102206000000210900000090848000001840c000008220a000000000c
  | 7, 16 => 0x24051018000000003c000901c402000000000c00014031048014542080c000000001e00001001010012a091018000031440c000021020a0000000001000240710080000048414000000001e00001091010000007084800000000240000000008000000000f0001c0910080000048404000021820600000000050001c011018000a4248240000000018000080a20300000000010000004840c0084a104060000002103
  | 7, 17 => 0x1c011008000003840c000021020a000000000000000608848000000003c00000000120003841203000000000280000000008000020820a0000012105000006088480000000038000008220a0000000001000000000100000048404000000000a000000a1050000084081800d5048824000000001e004140e209000000000200002048814000001c20a00000000070000084881800c900882400000042020000000004
  | 7, 18 => 0x212841048000040440c000020820a000000000c000000308080000038414002a81c40200000000090028a86100800000484140000000006000000000100212841018000020040c000000000200000c9103000000000580000000010000000001c005150c2010000000000800410288040084804402000000a103000000000900000000014000018a2020050508209000000000380000124404006aa10412000000a105
  | 7, 19 => 0x8000031442400002022060000041105000008408480000048404000010a21200000c5105000000000780000324404000001420a0000000000002828410180145430804000001c20600001011030000000006000000000240000212206000000e10100000000020000003840c0000000006000000000c00000000078000000002400000142060000006109000008688480000048424000021a2060000012105
  | 7, 20 => 0x60000000003800000000180042508205000000908080000048404000018a20a000000210900000800808000004840c000001420a00000000000002c649018000000840c000001c21200000000060000000002800000000040000000022000000000500024031018000040440c0001210412000000e10100000000018000043440400000000020000000003000000000280000000038000009a202000180e201
  | 7, 21 => 0x3080800120188240000000006000000a109000000000680000000030000001420a000000000c0000005081800000284140000000024000001210300000000070000032440c0000000006000000000900000030818000000002c00000000060000000000002828410280000000004000000001800000000030000084081800000000280000210206000010510900000000078000040440c00002022120000012109
  | 7, 22 => 0x90828014542080c000700c41200001051030001c051018000000000c00000142060000000005000000000780000434404000001420a000000000e000004288480000000014000900c40a0000000009002908090180002018804000000000e00000061010000007080800000384040000192212000000000c0000000002800020188040000000012000000000300000868818000000001c000100c40a000000000c
  | 7, 23 => 0x60000000000c000001c206000000000700000000078000002840c000000420a000000210300000628818000000000c0000000002000000e101000000708080000000030000000000a000000000f000004208280000000030000010a202000000000c000000108280000000030000100c40200000121050000c051018000000000c0000192212000000000f00000000010000000003c00000000180001802203
  | 7, 24 => 0x108280000214404000020220a00000c51010000020881800003244140000000002000010d103000000000780000000030000a824412000000000300000840818000030440c0000192202000010d10300000090818000000000c000000001e003540a20300000000008000020440c000000000a000000000500000000010000042440c0000202212004140e203000000000600002028824000000000200000c9101
  | 7, 25 => 0x50828000e404814000000c20a000000000c0002a091008000000003000000242060000000002001820310180000304424000301440a000000000c00004051018000000000c0000108212000000000500000090828000002840c0000014206000000000d000000000100000000004000000000c0000000009000000000780000038424000000000a000000210900000000060000040440c00000000080000012101
  | 7, 26 => 0x9081800000000340000014206000000000e000000108180000000038000000001c000000610500000000018000003840c00000000020004806203000000608080000038424004281c4060000000009000000000780000048414000000000a004140220300000090828000000000400000242120000000005000008208080000000030000000001e00001091050022a071008000004840400000000040000100103
  | 7, 27 => 0x246290280000434424000000000a00048812090001c8410280000000014000000001c005050c201000006088280000028414000000001c000000000300000648818000000000c000002420600001011050000007080800004304240000000012000380220500000000060000000003000090824020000006109000000000700000028414000002420a0000000001000000000080000000030000021a206000000e105
  | 7, 28 => 0x24051048000002840c000000001e0000000003000000000200000000008000000000200000c91030000005082800000000040000024206000000a105000000000780000028424000000000e000004910100000000070008500880c000000000a000000000600000628818000021440c00001822060000000005000000000600000048404000001c212000000e10500000000028000002840c000018220a000008c101
  | 7, 29 => 0x800848000000003c000000001400355082030000000007800000284240000000018000000e1030000005081800c900880c000000c202000000610500000000038000000000c000000000600324022030008207100801414208240000210212000000000c0000000001000000000140000102202004301220100000030828000043440c0000004202000004110300192409008000002842400000000060003812203
  | 7, 30 => 0x800002144140000000012000000000500000000060000000001c000000c20a0000012103000000000780000000038000019020600000000020000003080800000000080000000002000000000c000000000080000104414000702440600000c91030018a05102800020488140000218202000000210900000208818000042040c0000210206000001210300000000060000a204824000700c40a000000e105
  | 7, 31 => 0x480000000030000000000a000000000c00014071018000000840c000901440a000280220500000000018000041440c000002420a000000a105000240510180000430404000000000a000000e1030000062882800c5028804000000c206000000000500024011018000001840c0000218202005050820300212841028000001840c000000c202000000000f0001c051028000000002400000000040000012103
  | 7, 32 => 0x280000414424000a824406000000000100000000028000e008824000000001e000000000f00212841018000000840c000000001a0000812209000000000680000000028000020a20a000000000100004869018000042440c0000000006000000a1050001c861008000003840c0000190212000000000300000000038000000000c000010220200000c9103000008608180000420424006aa104060000006103
  | 7, 33 => 0x86080800004044040000082206000000a10900000000068000000841400a0a1041200000c91050000009081800000484240000210212000010910300000000010000e0188240000000012000080a20500000828828000041040c0000004202000000000c000008088480000000004000900440600000c910300000848818000031440c0000000006000000000f00000000008000000000c00000000060000101109
  | 7, 34 => 0x48000000003c000100c4120003841205000240510180000018414000000001e000010910900000000078000000003000000242060000000002001aa841048010d4308040000000002002140e20900000868808000000840c0000000006000000000b000000000280000324414000000000a0042012203000140110180000000014000000001e0000101103000008408280000000040000921a4120000101105
  | 7, 35 => 0x70828010d018804000000000a000000000c00000000048000041440c000001c202000000e101000000000380000000020000000000e0000081105000240310480000018404000008220a0000041105000006488480000008414000021a2060000000006000000308080000018414000000001a0003802205000000000080000000004000001c212000000000300000000060000003840c000021a20a000000000c
  | 7, 36 => 0x180000000048002a824412000000210300000408818000032040c000901440a00000061090000001081800000084140000024212000000000f00000010808000002840c000000c206000000000100000030828000000840c000900c40200505082030000005081800c900880400052104060000000001000000000080000000030000000000c00000021050000000001000000384040000014212004340a209
  | 7, 37 => 0x24209018000004842400000000120000000002000000000780006028824000000000a000000000400000808818000000003c0000000006000480e20100000000018000003840c00000000180000109101000000000480000038424000000000a000000000f0020a09104800000384240000000018000000000e00000000008000000003c0000082212000000000c000000000180000000030008080c40a0051508205
  | 7, 38 => 0x84084800000484140084a10406000000000f000000000080000000004000000001a000000000300000070808000000001800a021a402000000000f000000708180000000010000000000a00000000100001c09102800000484240000004202000000000c00000840808000000000c0000000002000000000500000000078000030442400a2a10406000010d10300000208828000001841400000000120000000009
  | 7, 39 => 0x292861008000000001c000001c2060000012101001aa051018000204880400828144120032406205000002088180000000010000000001c000000000f00000090808000004840c000000c212000000e10500004091008000002840c006aa1040a00000121010000003082800000484140000014212000001210300000000008000032042400000242060000005103000000000780000000030000000001e0042006205
  | 7, 40 => 0x908480000000028000701440a000000000c00000840818000000002c000000001e000000000800000868848000021440c00000822060000000001000000508180000000030000000001e000000000a0000000002800000000080001024402000000000600000000080004102880c000000000e000000a1090000000007800000000040007024412000000000300000000088000000002400010244020000109109
  | 7, 41 => 0x70808000000003c0000004206000180a20500000000048000041440c000000001800000000090000407100800000000380000000002000000e10100000628848000000003c0000014206005150820900000000018000000003c0000000018000000a10300000208818000001440c000000000a00000000010000005082800000000140000000008000010110900000000010000000000400000000180000000003
  | 7, 42 => 0x10818000000000c0000000006004141220300000000078000000000c000000420200000c9103000000000780000000010000020a20a000010d10100000608828000000000c000101c4020000000003000008408280000424404000021a20200000021050000086880800004004140000212202000000610300000050828000e00880400090144060000101101000000908080000018424000000001e000000000c
  | 7, 43 => 0x868828000000002c0000004212000001210500000090828014542080c000000001e00000000030028a841048000000000c000019220200000c11010000007080800000484240000000006000000e1030000003080800000304040042992406000010d1010000000000800000484140000212206000000000300000090818000000001800000000220000000009000008088480000000014000000420a0001802203
  | 7, 44 => 0x508180006304804000018a2020003909205000000000280000000030000002420a000001210900000000060010502880c000010820600000000000000007084800000000180042824406000000000300000070818000000000c00002122060000000008000004088280000008404000000c206000010d101000000000280000000010000021a202000000000f002828410480000038424000000001c0000105101
  | 7, 45 => 0x5080800000284140000212206000000000a000000000180148404814008402440a00000000030000009081800c904880c0000000012000001210100000000078000041440c0000202202000000000e001920910180000028424000000001e000000000f0000009081800000000140000014206000000000200000000078000003840c000021a20a000000a1050000000002000000000280000004212000000a103
  | 7, 46 => 0x50828000000000c000020220a0000000003000000000000000008414000702440a000010d10500000000078000004840c000000000600028852030000001081800000000140000024202000000610500192091028000000001400000242020000000010000000108180000000024000000001e00000000010000000008000000384240000014206000000000b00000808828000042440c000001420a0000000003
  | 7, 47 => 0x90848000a4208140000218212000000000e00000000018000a32480c0000000006000000e101001aa841028000000840c000010220a000000000300228051018000020440c000000001200000121030000062884800000000300000000004000000000c000000000280000000014000921a406000010c1010000003082800000484240000024206000000e10500000090808000000000800000042060000012101
  | 7, 48 => 0x10000a0388140000024202000010910300000090818000002840c000000001e000000a109001aa09101800d542080c000519240a000008110500024051028000003840400000000060000002105000000000280141420814000001c212000000000e00000648818000021440c0000000006000010810300000000028000004840c000000001200000c910300000030848000004842400000000040004806205
  | 7, 49 => 0x2928610080000000030000001c212004250820500000070828000002840c000000001800048022030021a0510180002048824000001c206000010c10300000050828000000003c0000000020000000000100000848848000000000c000000000800000021050000000004800000000240000024206000000000500228051028000004841400a021240a000000000400000000028000043441400000000020002812203
  | 7, 50 => 0x50818000e048814000000000a000000000f0010a091048000000000c0000024202000001210300000070818000042040c000000000e00000c110300000000078000000000c000002420200001081030000462902800000000040086824402000000001100000090828000030440c000000000a00000c1101000008608080000048404000900c412000008510900024051018000602881400000000180000000001
  | 7, 51 => 0x708080000000014000500c412000000000f0028a8410280000000018000001c202000000000e00000848818000042040c0001218402000000000700000050818000202880c000021820200000811050000405104800020488140000024202000000000700000000048000004840c000021820200000121010000009082800000000100000004206000484120500000090818000003840400000242060000012101
  | 7, 52 => 0x868848000000000c002081440a000000a1030002407100800d4048804000001c21200000c910500000000078000000000c000510a4120000000001000000708080000000004000000001e000000000f00000030808000000002400000000060000109105000000000080000038404000000001e000390d201000008608080095048804000000001e000000000f000000000180000048414000000000e0000000009
  | 7, 53 => 0x21a861008000003840c000018220a000010d1010021a861008010d430804000000001e000000000c000000708080000000024008480c40a0000012103000000000600000214414000002420a000000210300000000048000000003000001922060035508203000000908180109018804000000000400000121090000007084800000000240000000006000380620100004051028000002840c000001c2020000108109
  | 7, 54 => 0x82881800004144140000024202000081220500000000020000004840c000000001a000000000a000000000180000204404000021a206000000a109000140710180000000024000001c20a000010110100000050818000042440c000000000a0003802203000000000180000048414000001c20200425082030021a861008000000000c0000000002000000000400000000018000042041400a0a10406000000000c
  | 7, 55 => 0xc000900c41200000000070000000007800000384040000000018000000e1090000009081800000000140000004206000000000300000408818000040440400a0a1040a000000e10100000000078000041040c000000001c00000c910300000000010000000003c0000000006000000a1030000000006000d5048804000000001e000000210300000000008000000000c00000000180000000003
  | 7, 56 => 0x3800000184040000218206000000000c00000648848000000003c00000000020000000003000000000780000000024000020a20a000000000500000000060000002840c000000000600000c91030000000001800000000040000000020000000000f000004088080000028414000500440600000000010000020881800004344140000024202000010810300000000010000000000c000000001e0000000001
  | 7, 57 => 0x28000000000c00000000020000000005000000108280000000030000000000200000000070000000001000000000300000000012000010d10500000070818001230480400a0a18402000000a1050000000007800000000300000000008000000000100000000038000030440400000242060000000004000244290080000048414000101c402000000000c000000000780105008824000000000a000000000f
  | 7, 58 => 0x84081800000000240000000018000000000400000000000000e3048040000000004000000a103000000908180000104424000001420600000000020010a071008000004840c0000192212000001210900000090828000004840c000021020600000021010000007081800000000140000000018000008510100000090818000020440c0000000006000000000200000070808000000003800000242020000002101
  | 7, 59 => 0x6000004044040000212206000000a103000006488280000000004008a814406000000a10300000428828000002842400000000080000012105000000000100000000014000700440600000000040000005081800000384040000024206000000a10300000000008000000840c000000c202000001210900000860808000000003c000001c206000000000400000000048000004840c000021a20a0000084103
  | 7, 60 => 0x908180000000000000019020a000000000300000848848000600880c000500c4020002812205000000000600000028414000001c202004250820900000000078000a0188040000000004000000000c00000050848000000003c000500c402000000000700000030848000002840c000000000200000000030000000006000000284140000192206000004110300000070818000042040c00000142060000012105
  | 7, 61 => 0x78000000000c0000000006000000e10500212841028000000003c000000000200000000010000000000800000084040007024406000000210300000000060000000000c000002420600000c910300000868818001202880c00000000120000000012000000000600000000048000000000c000000e10300000000018000032040c000001420a004040620100000010818000000003c000001c2020000081101
  | 7, 62 => 0x78000004840c0000000004000000000300000000050001200880c00000000040042412201000000000780000000004000000000c000381220100000800808000000003c00000822060003802205000008408280000304404000000000a000000000a000000000800000000004002090a402000000000c00000090828000002840c0000024202000000000f0000009081800000084040000182212000000a103
  | 7, 63 => 0x2801090388040000014206000010d1030000084884800000384040000218202000381220300000860808000000000c000000000a000000000c00000050818000000003c000901440a00001041050001c0110180000038404000021220600425082030000000005800000000400007212406000000000c000000000080000430404000000000400001011010000007081800000000300000000006000000e101
  | 7, 64 => 0x800000000040000000012000380a20300000010848000a04880c000021020600000000030000007081800004044240000000018000540e2010000486900800000000040000212206000000000c00000000018000000840400000822060025412205001aa84101800004304040000004202000010d10300000000078000a32480c0000014206000001210300000000008000000002c0000218202000000000a
  | 7, 65 => 0x30000001c20200000000010000086880800000484040000000002000000a10300000000018000042040c000001c202000000000400000070808000002840c0000024202000000000400000070818000000003c0000000018000000000200000090808000000003c0000000008000001210100000090828000000003c0000024202000000a10300192869018000000001000000242020000812201
  | 7, 66 => 0x1c0910180000214414000000001e000000000000000000008000004840c0000024202000000001000000050818000040440400000000180000002103000008488180000324414000021a202000000000300000000078000000000c000000000400000c910300000000028000000003c0000000004000000e101
  | 8, 0 => 0x508180000000024000000c20a000010910500000828808000000000c000020a20200000000030000060880800004044240000000006000000a10500000000028000000000c000010a20a000001210300000000048000040440c000001c20a0000000001000000000280000000004000000000a000008110300000000028000000003c0000000006000000000100000648818000000001800001922120000000005
  | 8, 1 => 0x80000018424000008220200000000030000086882800000000040000000008000000000100000208818000031442400000000120000002103000000108480000000014000020220a000010510300000000018000000000c0000014206000008110900000000078000000000c0000212206000000a105000000000280000000044000010a206000010110300000000048000041440400000000120000000003
  | 8, 2 => 0x480000314414000001421200000c5103000000000280000048424000000000600000c1103000000108280000000024000000000a0000000003000000000080000000030000000000a000001210300000000018000000000400000000120000000006000000000080000000024000008221200000c510500000408828000043440c0000000006000000000100000000008000020440c00000000060000012109
  | 8, 3 => 0x860808000000003c000010a20600000c9101000000000800000000028000019220200000121050000064880800000000400000000012000000000200000050848000000000c000000a20600000c1103000000000280000000018000002420a000000000900000090818000042040c000000001e000000a103000000000180000000024000008220a0000000009000008408280000000004000020a20a00000c1105
  | 8, 4 => 0x82882800000000240000000022000008110100000000018000000000c000000000a00000c9109000000000280000000014000000000a000000000100000840818000000000c000000000200000c9105000000908280000304424000000000e0000000005000000000080000000014000020a2120000000012000000000380000028414000000001a000001210300000000048000000000c000021a2120000000005
  | 8, 5 => 0x380000214424000000000a000000a10900000000048000020440c000001c2120000012105000000000280000214414000000000600001091050000000004800000000480000000012000000000500000808818000000000c000001420a00000c910500000828818000000000c000010220200000000030000000002800001044140000000006000000000500000408808000000000c00001922060000000003
  | 8, 6 => 0x2088180000214414000020221200000000010000082880800004044040000000006000010d10900000000008000002840c000000001200000000050000062882800000000240000000006000004110900000000018000000000c00000000060000000003000000508280000000024000021a20a000000000900000608848000000000c000000000a000000000b00000000028000000003000002122120000012103
  | 8, 7 => 0x508180000038404000021a202000010810500000868808000004840c000001c20600000000090000000005000000384040000000002000000e10100000000028000021440c000021a206000010810900000808848000000000c000018220a0000000008000000000180000000004000000000200000c1103000008408280000000014000000000a000000000100000000048000000000c00001922060000000001
  | 8, 8 => 0x48000043440c000000000200000c51010000020882800000000040000000006000000000100000608818000000000c00000000160000000001000000000280000000038000000000600000000050000001081800000184040000000006000000610100000010848000000000c000000c20200000061050000084881800004344040000000012000000000300000868808000020442400000000020000000003
  | 8, 9 => 0x608828000000002400000000020000000005000000000180000000004000000000200000000090000000004800003244240000210206000010c10100000000008000000840c0000202206000010510500000010828000010440c0000000012000010c101000000000180000430404000001c20a000008110500000428828000031440c00000000020000000001000000908480000000004000020220a000000000f
  | 8, 10 => 0x5082800004044140000014206000000e105000000708180000018424000000000e0000105105000006488180000104414000021220a000010110300000848848000000002400000000020000000003000000000480000028424000001c212000000000200000000018000000003c000000000a000000000b000000000180000214424000019220a00000c9103000000000180000000040000002420a000000e103
  | 8, 11 => 0x10818000000000c000002420200001081090000000001800000000080000212206000008110900000868828000043440c00000000020000000003000000508180000000004000000420a000000000300000070818000000001000000000040000081105000000000280000000004000002420600000000020000000001800000000140000000012000000000500000868848000000000c000021220a0000109103
  | 8, 12 => 0x8000042040c00000822060000000003000004288080000000014000010a202000000000100000428808000002840c000001c202000000000c000000000280000000030000001c2020000000001000000000180000038404000010a206000010810500000840818000004840c000000000a000010d1030000007080800000484140000024206000000000000000090808000000003000000242020000012101
  | 8, 13 => 0x18000000001000002122060000000009000000508180000000004000001c206000000a109000000908280000000014000010a202000000000300000090848000000000c000000000a000000000500000000028000000000c000000000600000c910300000000008000000000c000000000000000000000000000002000000000140000000012000000000100000000008000002840c000000c20600000c1103
  | 8, 14 => 0x1080800000000040000182202000001210300000608808000000000c00000000060000109103000000000180000404404000001c202000010110100000808808000042040c000000000600000000050000020881800000484140000014206000000000300000000018000043440c000000000a00000000030000062884800000000040000024206000000000100000050828000000000400000042060000000005
  | 8, 15 => 0x18220a00000c910300000000028000000000c0000024206000000000100000090808000000000c0000024202000001210100000050818000004840400000000060000002101000000108080000000004000000000600000c1101
  | 9, 0 => 0x3000000000280000000014000000001200000000030000000001800000000140000000006000000000900000000018000000000400000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 6 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 7 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 8 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 9 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 10 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 11 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 12 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 13 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 14 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 15 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 16 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 17 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 18 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 61 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 61 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 298 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 298 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 801 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 800 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 801 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)))) (range_split (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))))))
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
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 272 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 280 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 20 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 20 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18446744069397604864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_111153__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_111153__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282366524797650762924866458673217536 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [15, 1]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340282366841397085288213357385658198528 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18446744069397604864 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_111153__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_111153__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 10
    ⟨fun i => (33 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (9 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_111153__k12_aux
theorem PEqualNP.Outside.V_meta_111153__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524797650762924866458673217536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524797650762924866458673217536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_111153__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_111153__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
