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

namespace PEqualNP.Outside.V_meta_95732__k12_aux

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

end PEqualNP.Outside.V_meta_95732__k12_aux

namespace PEqualNP.Outside.V_meta_95732__k12_aux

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

end PEqualNP.Outside.V_meta_95732__k12_aux

namespace PEqualNP.Outside.V_meta_95732__k12_aux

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

end PEqualNP.Outside.V_meta_95732__k12_aux

namespace PEqualNP.Outside.V_meta_95732__k12_aux.PermInputs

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

end PEqualNP.Outside.V_meta_95732__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_95732__k12_aux.TableSearch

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

end PEqualNP.Outside.V_meta_95732__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_95732__k12_aux.BaseMask_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1337577757777777133757775777777713375777577777771337577757777777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (29, 13), (45, 13), (15, 14), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (54, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (35, 33), (35, 34), (39, 37), (45, 37), (39, 38), (54, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (47, 46), (62, 46), (51, 49), (51, 50), (54, 50), (58, 50), (54, 52), (55, 53), (61, 53), (58, 56), (59, 57), (61, 57), (61, 60), (62, 60)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 29, 45, 15, 19, 19, 23, 29, 23, 54, 27, 29, 27, 58, 29, 31, 62, 35, 35, 39, 45, 39, 54, 43, 45, 43, 58, 45, 47, 62, 51, 51, 54, 58, 54, 55, 61, 58, 59, 61, 61, 62]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 13, 13, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 30, 30, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 46, 46, 49, 50, 50, 50, 52, 53, 53, 56, 57, 57, 60, 60]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 30
  | 5 => 631
  | 6 => 2420
  | 7 => 2315
  | 8 => 381
  | 9 => 15
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd9c38ef69e8d4a5d9a94b84e86eab903793b125754e8e209529558594c84f5b54c13e07446d4f704441758ad425e190b40d0b565388521d23557802f355457a3325eb5122fcc839122d0c3ae1dd87d441865673b12d01cf711a48262109d42460c5168530b3993690a7c1d310796d1a106ce0809029a679c
  | 5, 0 => 0x59fa0520595b374058069d70572929b0567b1ab0544766a052f5a24052925a0051a5e23051903c5051062ac050eb8cf050e447904eb459604dee23104beb3ac04b79027049486fb048ec2600474ab23046be89c0434387b042a414f04063dbf0404040e0400495003e2f1fd0390952c03795f7d0320e304031c4de3030a698f02f2b24f02c84afc02bf5d8b02b2047002902a8f0274a77e0264e60502330da002180e940210849f01f057a701e0923101a32565018ab4b9018033d3017a2a71016d6946015dfbfb0124a96f0120db54011a6fe700f33fe200e8f75200e6048c00aede7a00821d67006ba71f005c67e00041f02f003cbc3400187029000b4ff8
  | 5, 1 => 0xa32b0e20a0f96e709ed60f509df4da009d5cce8099b45ba0988a887093db9dd092dfac70922cfba09116df20908f4ec0906629908ea74f808e2b60e08e2017808c3991908b522cb089fd14a089df6050895d207088f4b35086dab0a086a423f085e3f96085a9e4a085961460856a0f0084ca0ac082c4eba080c21b007fdeee807dbd56f07da9b9507d0392a07c3664107a5fb780786c91b077eb6ef07781285077334ae076c68e407676aaa07327e3c070001e806ff6bb706e0f0a906d3472106d1856906a0ae58066a004b065b587506551a7b0637d1b406227a220612687a060f547605ed0ee005e6fb0f05d86dab05d7fdc005d5107705b9ce1405a44d61
  | 5, 2 => 0x10e0af0210cdf36210c5c74d10b0b0831082aff1107dade2103f675c103a32ce1038df7f1027e9190ffbdcf30fdf501e0fcc86af0f9784990f91a5340f706d7d0f621dce0f5076520f362b850ef0d8790ecc18040eb7c8080e9035b50e7a7e260e530b4d0e469a420e4434350e353e420e2ca0d10e1f657e0e05c63e0de261030dbe59830daa60ac0da3e3d70d807f6e0d52c3150d44a6840d2a62b60d1af5dc0d1ade3f0c9b10900c60027b0c47e9340c446fe10c26bec80c21643c0c1bdb110bf1ee1c0bdb43df0bd981450bc4ce6b0bac2e0c0bab50900b9455760b8fa1370b89472e0b8602530b4b80780b3697450b024c290ad33e870ab224350aa18a38
  | 5, 3 => 0x17b30ffb1784b6451771960e174994ba17495faf170bcf961702bf1c16d8f6a416d130fb168204441675ddd51673b498164a57fc16491d0e16391daf1629f0cc1624cc9d15fbd05315dae73615b3d9bc157be03e157806ad155505e6152b3b6b152a56e614e8902214dcdc7514c666a21497e6aa1493e22014441364141269c814004a1d13d81c22137be6de134ad0bf133d05f81302698c12df9cc512ba91ee12b7cbc3128e6b291265aa57125c75c2124f8ece124bcb42124addca12470a6d1231548a122e659712177d551213b3d511d02e5511cff99d11cf11dc11a820b9118c68c2118190521160989f113c7a69110f3f3110f9934110ec821e10eaaa81
  | 5, 4 => 0x20136bcb200693521ff83fdb1fe44c671fcb7dfd1f7c74eb1f495d411f38435c1f1262581efba4851ee318931e8f0cd91e832b311e7ef0aa1e5f35391df30eb51de2e68b1dbad2621d9baac91d9231421d8412091d74dfd61d2e9afd1cf478541c31175c1c29090b1b8ebd241b64fac11b5a76a01b352ed01b03d2c71adf90f11a4728c31a38531a1a33eaa819ea0ac819e27b8519d46b2119ce4a4519c0153c19bd1c0019a104931993a9bc19930de9197bc2ad1967a483193eaa47193b4e32191127a818f9712718f17dc018e34bd318e1ace518dc844218c117d718b6d4361870c544182cedf6182ae4c8180882bc18043db517d98c6417d3527117c32cfd
  | 5, 5 => 0x28d2e0ac28ac738628a27a5e286d775c2805b1ac27ece6bb27d86a5027d71b9527a36ddf279939282736bb0b27142734270cb2332707fb9526f65cf226ed4ff126dfda4d26b58f4f26acee3626738259265ea2a226594c6b265430252646df02264411ed263f3d2a2632c5b2262d7e1725fc5b2125da925e25c51021259d3afd2588d627257332b8253224302518451824bebf0b24a6c37c24a0ce3a248a9d532483ba5a247cb6d924470a942420cbb6240c4ab023d81bec22ffc70422d49d6b229c5b08225d81d0223ba8672239f7dc221da9c421eef10121aaeca021a7032c212b98ba20d6567a20b2a3e020918b2b206032252049f6ec2044a5e8202dc6a8
  | 5, 6 => 0x37f1b8ac37b2121a37ac85ac37a89892371cea9e36f2f63036b5afdd36909a1e364f9d26363bc0c5363b10e136366c0935eb438b356edba3352629fe3519fd053516756f34ea9e9734bd90e0348c10bc33abb890338e880b32ad63f03272dab73259a16c325494a5324c221f3240ae66323de6d731d896c931d329ea31a53936317fc6e43063b66e303a565e2f77a1012f4c54542f371b8d2f26bfd02ef247fd2e7dae622e45444e2d6a14c92d6241c72cee67182cc9f7b02cc4e8f12c84baf42c6d8bbd2c66a5fe2c5d3d4b2c44b1d42bfaf1a62bf1e7132af5532d2aeaee4b2ade59a22add25a42aa78f422a9cb6c32a1a06ac29b64a94299fe72428db4cef
  | 5, 7 => 0x4d2f742a4cc38b1e4c63c3614c5df0c14c29bb3d4bcbc0434aaeec2b49429f0c48dd8c9e484a3308480b5dff47f4770c47ddabc147aba49a473f42b5470d5c1a4641b460459e6040456ff30944ddfccc4497f38f447b69254470ccea438f0ada4324f28c42d44ff0427f3e614238e24741201b1240fffe8e40e371b940be178e40adbc1d403ee88c4017d84e40046e793f4a30013ed07a833ec96cae3e570d8e3e52f5c63d6eaba53d4a56fe3caec6863c37b1673bc5f9663bc2e4f33bb506bf3b5d55c03b5155e73a37f6cb3a17930e3a0c32a539a78219398eae6f3965af5d39504f1a393de2f73926c3d03916292d388521d2386ff650380c80ab3805794d
  | 5, 8 => 0x71a88bb470cf08ab6f764b206ec4cda16eb7ba006dd557c36cdc096a6cae77646c510c506be9998f6b5dc2a46b167bae6a0392d169d58a0668e45a52686ebbc767a6daa4677af471673bff0566f59f6c64b28cf26488d2b46418b0fe60e7af52606925f85fce6e385fbe0e885e56ef375e12efbc5d76561b5d3a00375d0fd9ad5ccbd61e5c703f995c662fdb5bf9eeb15aad02ab5a7f17a95a73d5ce59c6d72f58d413f158a7621a585d33e057ff0138577e879a5759d2ed56f23da956e15187568b831955608d7954fd1e2454e8e209548cc0d654543ed553b31d2b52dc1e365285962050ae94b54fc657474fba70d24f319cc14efd562c4ebe23784d97bcf5
  | 5, 9 => 0xf03ee7b0ee73d4f5ee5755dedcf252add8a98cf6cb6a6a4cc6f26a78c4469184c395a051c155b2d5c08e9276bd0c9d68bc341a3ebb22b90bb9377e37b525345cb35f18a9afedf19dab0add70a370d0359f7ff9d29ecf474b9e5f2d049ca2b8649a490eca980521f097d6b4b9975db5ad97049d7c969886c89671224b9366c03e925f4b029117b8cb8f4b389b8d86e6408c3fd93e8b1bffa78880e65087464d3b8642cb4683eac697836ad7a981b4c30780458eaf7f7b27ae7dffdbee7a3ddd45792dcf2678aad39d77d72b6a775591667646687275a7019975718626
  | 6, 0 => 0x1062fff0103186b0102863f00fb315800f837a200f65fad00ee79d000e7469500e1fee500e18dd100e0a26c00dab3da00d8422400d3b89200cd8c6100cca73900c9064f00befdd900be3fc100bd324600b70c5c00b639e500acec6300ac77c700ac167d00a4f4cd00a3834c009cd922009be4ae00989ce9009897e00091fc190091e33e008fdfe8008be3f1008a774e0087cf13007e69f1007bb00700750aec007364aa00727a27006f14cb006cb4200069d0fa0065c9cb005f7c1c005cce84005c5ad9005541560050cc1c004b5099004a217e004763330045e5f40042c54800425cb6002fe2aa002c8c590026c609001c97a0001b8a0c00192d3a0017a187
  | 6, 1 => 0x2557258024f9ba1024e60ec02498483024969be0244d23d0241d0210241cc920239feee022f4392022e9d2e022e4f7902231dce021d63810219a9f10213386f0210849f020ba2f301ffb02201f714ff01f51ec301f2201601eb5aa101e9312e01e5e3b901e3465901dfd9ae01db5a8701d99b5b01cefbe801ca37f801c2010201be3ae101ba587c01ae76dd01ace54001a83f9801a59667019f0b1a019ba50901910e2801901264018e61c2018dc69701845ec80181ed49018033d30179642d016e9b4a0163c14c0160e9cb015ec294015cc95d0150851b014fa0010149b530013f76d00137d71601350038012d0de00120db54011f2a610114df450111ed8c
  | 6, 2 => 0x3a06415039f4f0a039e6cfc0393bb17038f44c6038d93c3038c37810381bd8503749b4903733d09037145f2036bb4ee036999830365989803588ced03539358035345b303451a77034440ec033ffe89033bfd6a0339e2c50328db77031e31950315954a0303658802faee5c02eb356802ead73d02deeb6b02dae42902d7acca02d3560302cf1bcb02cae5a902c7c32d02c4afaf02c2a20d02c1c4fc02b9657902aee6e102ad9d7f02abb86a02a59ea3029aba18029513210291d4570291d23e02901619028fc486028d0b2d028bf98b02810387028101cb02802ea2027b2012027a0c9f02777a0a026a9a99026a35a2026870fa02683d8b025aed350257f84d
  | 6, 3 => 0x4d7657904d3617504d17f0404ca04b404c0635304b90bbc04b7680e04aba3a004ab2e4604a5de4004a498b204a41301049b3b360497cc7304965302049486fb048e6f90048d8e2a048d7b780484d7d504808a18047eaf81047a556f0475c6ed0475bb670471b2cc0471ae33046ce9f7046820bb04665bd60464d5da044bcb6c0446faf7043c69da0436fa83042db82d0426b0b00425d1c3041f1a0d041de1d80414cc56040d00fb0408d988040646b903f36dfc03f185cd03eeb3fc03eda9b203e76ac403e740e003e366c603dd71e003dc736803d34d5803cec3b903cebb9d03cdea8503ccda1f03c58e2103bfeaa503bf9f4103b271f703ab696403a14ccb
  | 6, 4 => 0x6361b6506360f23062f0c03062f0307062e4e50062b71ab062b05900613fbfd060d9347060b12680607d0f006077b0f0600865905fa89a105ed797505e904de05e48dd905e2dac805dd4add05d96b4305d1b82f05ca9b8505c17b5605bd900205b8ca0a05afdd2e05aef90505ae85da05a8053e05a4b19c059dbfec059d6cb6059bbf80059bb072059969f3059428310591465e0583c7230583ad9605813130057d01e00579d9d60572c39305641e3305640f8f055a8e070542b40e053e08c8052aa7f9051b8f7d0510e527050a3e6d050953e50502f1c205023ccc0501d4b504fddfdb04f75db804f5baf704f2b62404e3bda904e2dfd304de21af04d97e2f
  | 6, 5 => 0x7efc3c507ebdee207ebb5b207d9980a07d6245007cf9e6607cf2ab107c3664107c11bd707bda17607b509fe07ae6d5707a4cd0a079efc01079dca25078e706a078a96eb0789acb307812a21077c0a4c075a891a074982340741fdc6073a836f0730263f072161d307186cb3071524c4070d1f64070c636b070bdd3a07042b7d0704176206fea36206fc281606e2112106da1ed606d5697c06cb4b7c06cb320706ca59bb06c905fa06c00e7606bf05d606b8441b06a7647906a52cb906a2fe5b069258a80692422806837301067c9ebb0677e9a50676d0970675b4df066e0005065f4502065d0b69065c0023065761c006551a7b0651610e0646c35e0640e676
  | 6, 6 => 0x92e939f092e2d57092d3fc609267800092665250922336c0920270909201f0609156cc509153247090d4df709087c2d090848e208fdeb2d08f8cd7008f8625308e17f5208df9fcf08d8633a08d7e4ff08d262cd08cd66d508cc56d508c0554c08be912908bc314708a1de3108a03b35089efa38089cd79c08973b3f0893e5280887687e08829ab4087ed4a808797af7086fd4a0086ee2a8086c9d1b086a423f0869f13008628043086186ac085aa5b6085a9e4a08590a910851c2c108500c480843b6e20834c5200830c949082bc908082b464008270f1008249ee50820ad41081e2fb9081c263008132100080bc15007fcb88507f7eb9f07f494f407f41032
  | 6, 7 => 0xaa1cf6f0a9e39540a9abd830a993d830a9877ef0a8b2c920a7c5a220a7b00cb0a6ec7600a5e055b0a55a8de0a4e23990a4914f20a3166500a30135f0a2ff93d0a27db870a20bf230a2033680a18cc7b0a1396f90a12bfb40a11e5960a1005cd0a0b93ce0a04324e0a0383500a02fc3b09fb799b09f0755709ecd29209d6f94b09d6d22009ccbbab09cb9c3c09c769de09c73dd809c0f3c409bea69c09b23e7109af71ed0996f90b0995bf55099584e20992736f098f5691098e415109862aa20981a49009807242096f3d61096ed8260969cfad096762850964aa4509625fe3095d930e095577630954d8b60951e3f909468322093e4fab093c0ae309382631
  | 6, 8 => 0xbc0d8de0bbf63a60bbc03c90bb38c9d0bb1c19e0bab50900ba3757e0ba29ed30b9f831e0b9c50330b97d06d0b936b120b9091c80b8bf4440b87fcb40b80616e0b7ed05d0b7c9be30b7b404e0b7b3c9d0b7517380b74d06c0b729e8b0b6eaef60b6cc0200b6cbbc20b5ef8540b5d39a80b578d280b50aca80b4f85770b3cc6650b38701b0b367d460b357b710b343bfe0b2fecf00b2cfaf50b2902880b26046e0b24152d0b22d3e30b229a970b1e716f0b1da6860b101b2b0b0dd6e20b010a000af65d4e0af3a6a40af2c45e0af026500ae8bdf00ae531410adfda080adcb21e0adc78650ad985700acb49790ac798c10ac6d43f0ac286360abc48460ab06188
  | 6, 9 => 0xd3c061b0d3bcee60d2ea3550d2c3c8b0d2863950d1e8ef70d1cc07c0d1b51950d18be180d1177d80d0b5e1e0d0b08f30d096d1f0cfec2bc0cfd6a980cf477cc0cec45350ce42c2b0cdeac8a0cddbc300cd51e5e0ccd668a0cb43d4d0ca9294c0ca7b2fd0ca69a3c0c9c4aeb0c929c5b0c80637d0c74510b0c71d3190c64b9ee0c5f582c0c57c7930c4d39ef0c4498220c43f3740c43ab380c4157f90c3f5df50c3a4ba40c3786d60c352d050c3352650c29e4330c28a84b0c25e2150c2415c40c042a060c0016240bf9058f0bf6f6b60bf510850bf108070bee43d30be912570be875840bd7c10f0bd1a3d50bcc66dc0bc490ed0bc13ead0bc135df0bc129ba
  | 6, 10 => 0xf4847b00f3b75f70f3383bb0f2acf8e0f2769580f1c8bc00f15a9aa0f03c7e60efa27530ee350580ee0cbc60edbde1c0ed39ccf0ecd84860ec935480ec3160f0ec16fbf0ebb694f0ea617b60e9209840e87c0f00e8603f60e84973e0e71c7c90e6e02020e6c6dc30e66d5a00e5f9be50e5d4fdd0e5208340e4048560e37261c0e360fd20e341f610e2a22f10e28634f0e24575d0e1d25dd0e1cadd00e151e590e0099080df0f45b0defd8250decd2cb0ddfaac10dd3fb4c0dcceb520dcbb3cd0dbb90030db8e1480db7e9f00dace2070da3e3d70da0b3590d9ec4430d96bff00d95927d0d9053900d8956360d7e698a0d79bdea0d792eac0d782d330d4be32c
  | 6, 11 => 0x10dd3d2610c1dbcd10bd61d110b8da5a10b8448710b690fa10a4f23b109b66ca108ec06b1083bf8b1082aff1107771ec107730dc10709830106d269f106cc65b10685f98104e5624104cecd8104a44851043352c103f675c103ecde710382820103339fd1032d60f1026044510231a4910173b45100b9c5e100865991006a6f61002f56c10021a8c0ffbdb9e0ff61a5d0ff1773f0ff134b70fe6187f0fe4be7e0fe25e620fe0a80e0fdb0c430fd93d020fc992600fc7aa9b0fc014210fbaaaf00faf3bf90f95ffaa0f93ce6e0f8e07bd0f7bac530f74efe90f7467700f6ef6ea0f6ea38c0f6cf40a0f680f600f6557570f60fab30f4eb10b0f4d48a50f490c58
  | 6, 12 => 0x12843a7d127b6f82127a4e5b12799df71273b2b1126668dd12619a5e12594f53125115ad12509baf124f974c1240eb1c123931bf12384b9c1236c2bc121beead121b64ce12184fe81213a42c12135e2e11f8608511ef700711ecbc1511e5709011e486c211d9b1f911d334b611c9ebb611c868cb11b745c411b5f3a911b16bb111b08ba911abc4ba119d12e3119acc7311983fd81196bbb71196a32d1194b3c51193e272118ec403118b010e117764021174cf8811739f42116fdc52115852ff11534c7a11516950115101ac114c93fe112fc2b2112d2c871127b5a8111ba5fc110f3f311102dc431100919c10fcf77910f74e9e10f3f81b10f32b8e10f20ba4
  | 6, 13 => 0x146c33c0146ac10b145f2e35145bf96a1452f0ed14526c571451c006144961c4144949e2143b8f3d143aeb031438ce341436e1ad14324a68142eae5d1424807b141c1a5a140d168f140cf748140a0f1213f8903e13f51eb213f10e5c13dc43a913da70f313d1912513d132ee13c5d12313bf058c13adb71a13ac94f913a64a3b139c0c59139a85801398cf2013960910138d8a001385e075137f4a30137583b013701ad81365a50e1364ec821352bc5b13529de2133c9e32133998221334c34b13217b2a1318033d1310f073130c48f512ee8bac12e7ba8c12e3390a12d7a84912bc9fe612a967bc129fba03129a487e12995d361296758d1292ec14128e6b29
  | 6, 14 => 0x163ef2ab16391daf162468c7162330a3160e44fe16050d9c1603e410160094ca15ecc73f15ead33515e42bf315dea57e15de1d1515d00b7b15cbd59815ca161915c7ab3f15c5430d15c20b6015c12b8415c06f3f15bdc57e15ad8d6715a4b48c15998c5a15938c9a156a277a15614150154e30d4154e1e19154d2f32152fa1eb152e3a81152bd675152750631521401e151910ec151262d51506566a1503e7d115033ee114fb233614f9249614f898b614f492d414ecbc7414e4bac014e3fb7e14d1acc014d1858d14d05add14c0749514bea4b314b6f80d14a95d0d14a86e2714a6c669149e7943149b0f271493e220148e904f148bcdb61480d5b8146e3b2f
  | 6, 15 => 0x181a0a2b1818dfbd180018b717fbb55617f765d717f0fb2117f057c317e8349417e0e95f17e03d7417da051617d7514317cf900617bd4d0917bb6a4017ba9bd217b392331793b40c178a551d1785a66b1784b645177aeb7c177849171771ce7b1764fd2117634669175e5ea7175938701758776617580a5d1755dfba17514296174921511747d1f1173f36cb17244944171075c81710357f17099e9216ffb89516fc6e8e16f6b7b116f5584d16eb98d016e753c116e274e916ded64c16ddd59716d64a5716c87fb616bee43016bc1d8916bbd15216af169016a298e0168560621677279b1661bf1d165fa01f165a87591657991216560b63164889c716477b42
  | 6, 16 => 0x19e7439319e65c6919e053e919dd3b4719d5b3f319c76e2d19bd74f019bb7a84199a2eaa199323e819927e9e198767231985e13e19797ba319718f8f197112811970d98819645aee19613bd6195e78e319533fed194f57a0194f3cde193b4e321935861c1932b048192912271926aa07191f06001916c4bb191307e5190ecf9319076dd618f9202618efb29c18ea08a118e61d5c18da703518d715d218d6224118cf46b918ce0f6818cb61f818ca76a818ca480618b8039b18abc83f18a66e6c18a44307189f13bb1897d38f188c27e31888406a186df0cb1865ff62186000bd185cc8881851cea518488740183502de1828ae281827952b1825647c1820ada1
  | 6, 17 => 0x1c5e07831c516d611c23137f1c1350aa1c1118451c0c5bac1c0803831c03171e1bffb0231bf7899d1beeb42f1ba15a491b92d6461b8a4dfc1b8656111b721e431b6950031b67f3b61b6332c81b60c8a31b419a0f1b39a42a1b3572661b3472a41b33b3901b2ada611b2408391b214a641b1e588a1b10d8021aec29091ae71eae1ae10c791ade0a011adbb9391ad481ac1ad3fef31ace6f341ac176321abb557d1ab6b2b41aab26fb1a9f87a11a9f308a1a9cccc41a9cb6d11a9b7ac61a8f42491a8754101a7b98c21a7993a51a65c29b1a6462fb1a57fc841a50c0341a46890a1a40f9a01a3893d81a2269451a0d9f631a0932241a02fbb019f84c0c19e780ce
  | 6, 18 => 0x1eddf9b11ed6df141ed01ac91ec4324d1ebcc06f1eb9ef611eb77de31e9eaa3c1e9d8e8b1e97d94a1e8f67721e878fdb1e6fc6b61e6ad68d1e687ddf1e6814ec1e66a6291e65b67e1e5a58721e54ea041e48f4a81e48505b1e4049731e3324dd1e2e7c011e29e6501e22a64b1e0ab1981dfcc1d01dfaccf91dea73dd1de5e7051dde4a281dcbe9521db842d91db008b31da0124b1d9633771d75c58b1d69e71f1d63eb901d6131741d5d571a1d5717841d446bf71d398e451d37b3291d1c89c11d1b4e7b1cf954b51cf8afe61cefa2691ce32c201ce203a31cdd7e9e1ccea1661cc9e2111cc178591cb36ea21cadf50a1c8434891c7dba851c77a3cd1c7377fc
  | 6, 19 => 0x2113a0df210a6ce62103d5962101e8fc20f9e7e720f5993f20eb5c4920df664d20de99fc20ccbe6a20c3c45820bdf73c20bc737620b8b6f820af3fa920a0fee3209640882093f525208c3587208a20e7208910762082a6d8207584f92070b7f12056fe67204330012042ced6203860b2202824552020a53b1ffc457f1ff97c191ff761ef1fed56a61fc4c5c31fc0c1cf1fbba0601fba057e1fadf68e1fa3bfff1fa0e8f61f96ba2f1f88d6211f7782711f6effb51f6dab521f699db41f65ac821f6529531f5bf48d1f4c26171f45a2211f40ff8f1f3cdda51f3b4ca21f32790f1f2585e31f172f111f0c55c71f03a3c91f011d7d1ef74a491ef3ac2a1eeaf9a8
  | 6, 20 => 0x2390d12d238ffd4d235ab6f92346f7b6233a8c972327312b2310ea49230abddd23077f2c22ffc70422f2202322e640ba22ce584622c6458d22baacd122ab2b5622aa59ee22995af52296435b22906fcc22868cae2279cfe32275e3b3225bddf42253574a225083bb223e7f7f223e70e122218d6a221ef2572208f655220680fd21f4a92121ed8f6e21e8ee7221e05e2521db2b3621d29dd221ccc92921c489e421b6f69f21b5352a21b2d38621ab377621aa0b3e21a0e25621a0cb9b219fadc82198de0a21943e162191a39a2184f86021737a2d217277252169ce302163d3e1215e3d66214da0622144c624213d7595212f57a0212af22a211d84ae211408c8
  | 6, 21 => 0x261b9b9e260e3e562605bf832603b67925e18e9425dcb07125ca43b725c9423a25be939b25bcd45625b4f288259aa1e4258ea35e257a169a256c2a2c256c1e3d254a63d92540af11253eafb4253b3688251a676725190f6c250960e025034af024fd4e0e24f4ca3b24f0910624da015e24d3075b24d2bbc924b8660824b84e6424b6b22e24afbc7a24aa78652491f740248365a42466384b24636d24245e970d245ad82a244fb7a5244eefa4244e6e822443bec524407d6f243ef4522439f4d32433f95b242f2a3b242e0fc12428746b240fff62240f83e9240dd491240d844c240bd470240448ca2401be6523ff551423edaee223d7838723c7d1c923baabac
  | 6, 22 => 0x29af92eb29a959662992874629872bc029855cab297606bd29603bb829522dca2947fc6c29439d4629437b8b2942bf282941ad86293380452916e60a2914b24729115847290dd9a72900f83828f8e07828f27fb2289a8032288c8461287df1f9286b415c2854ef0d28528f692838c7012837947928238655281492ce2804c45827aa362c278b127127893ec22778680727743983276c305f27699433274253672740629a272b9591270e103a270d884526fd739926f4fef526e71a4226e16b4626db41ca26c8092226c34fd926c110b826ab072b26a0ed4c269199e1268561d426647a1e265ea2a2263f3d2a2638868f2631fb42262d7e17262c31e9262a9ba1
  | 6, 23 => 0x2c80a16b2c7adf122c79df8f2c7979492c5ad3112c526c972c4062092c3d2ba12c320dc32c2b83452c2852ab2c21566a2c18d5572c140e392be89f312bcbc84d2bb2b3462ba4cd302b9f93062b91b00f2b90740c2b88c5f42b7c0f682b6d0efe2b6c3b472b64bd4b2b5e3ba42b53a2612b4f3e9d2b4a79732b42ca452b2bedc42b2511bc2b1cb5e32b1006e92b09b1fd2b0921fc2b00f02d2afab6e22aeb64862aeaee4b2adf1ef62ad2ebc52ac00db12abe4b0c2aba11ba2aa78f422a96a7262a88c4932a7480902a6b71c72a6652ab2a4a9bf02a45350d2a3bfb532a05b3bb29fc08e929e3906b29df9b6029cd635f29ccedc429c9021b29c22d0c29c1f047
  | 6, 24 => 0x3081e13e306518b6305dfa37305c42c73050539a302a4c0930007d562ffc9fb92ff5ce712fad76872faa8ba62f9ac0152f89faa72f8145f42f7821692f5815ba2f55765e2f40ad2c2f2faa442f2cb9482f1b04ac2f0532642efcda842efa61ae2ef3c2e42ef1b4bc2ec839fe2ea4db292e9ce2982e9a2cd52e907e632e851efc2e7dae622e74dc9c2e70aaaa2e6a7bd02e59b5882e2a83e22e24c86d2e11e0892e010d7a2dee8bd82dd7725a2dd5816c2dc7393d2dbc15d12daa27632da8a4fa2d8b07e72d897e942d89722a2d7ff3d52d7a57b02d6cf6082d5ca2722d22b5912d1b537d2d137cf92d04ad4c2cc4e8f12cc331062cadb7d42c8adbc72c8268dc
  | 6, 25 => 0x341efb2d3401b18733d81c3833b98e6e3386d414335e3b17335167a6331d83e433185b6133144e14330f6c6f330e4455330bacfb3301539932f28c0d32f2736332d7c5c032cd285932be51fc32b2eeea32ade1a332a89138329cb4b13289ad0132825ea1327d82ed32754a6e325cecbf322ac55a321f9cd4321ca44d3202603331fa68b231f8ef7731f3c1bf31f1b7eb31de326231d65bae31d0477431cc0c8431b04ed031afc0ed31962a7a3187d0f1317fc6e4314cc3f83148409e31404db7313195d03124fa8c3123c3e8311fc26d31098b2230fc0aa530f9f09930f85af530d9222c30d5c01f30d4524130c7c86a30c4d95630a1277a308eeede308465c7
  | 6, 26 => 0x37b5b70c37ac1c7337a7ae5d37a2523937a1cdcc379138d2377e900a3779c471372711bf370f68e53709c21436ff490236e468c036e405d536dded4536cab34a36c889e836c80aa036ba34273688f87536825ce4367d320b367776ea3664cb11365cdbde365b339e3645bedf3642c5e63642106b3627815136132eab36111d9a35fdabb735e5c66435dcd4bf35dad3d435d157be35cf3f3035bd4b8d35bba59935ab5f8e35953d5835893c3e35530a6a3551f732353a7b183535dc083531c7fc352bb3f4352aced23526cdde352629fe352431593511952934f871ab34f00df434ea9e9734d4aca134ab5ceb34987d2834863a1f345cb71a3451925634305c92
  | 6, 27 => 0x3b819e3b3b769cc63b5b6fde3b4702f83b436f233b4086103b36212e3b351eb83b29d4dc3b143bf73b0823073afc302d3ae2bbaf3adbd0f13ad937da3ad5428e3acd4b483abb39b03aa9c8633aa212743a9fe2813a9718583a96d0a33a95815a3a9045563a6c13dc3a16567d3a0efbaa3a0ed9553a03c26d39ecd2b139d22b5439c2bc1139bd464139bc928639b0485739a6114f39a53f30398fc0bd39811a24397ee0ce397839243962ccee394fc23739484975390b3f0738e8359438dc827438da67ec38d287f838c8cfb338bab392389bbde3389ba639389b13e0388498933872761e385d4ab8384375753830bfaa382a02533816acc237fec19637b687a4
  | 6, 28 => 0x409c25a64094e29f4088f72c4075e6c8405f44763fd6577f3fcb59123faea5383f7e68c53f7e29593f78a8733f5349a13f382efe3f30152b3f2fe7f63f1990a03f17c4553f1774a53efc1a123ef9e2a43ef8583f3ef0c39a3edffa4b3edf2a5b3ea122273e59453b3e52f5c63e3e46873e2614103e25ae973e22a11d3e0ff62c3e02e4573df093bb3deba2863de237693dd336e23dca346f3db296183d8ac2a53d82218c3d5e8a573d50ee083d4606a03d125d003d0d47f93cd2436c3c9b86a33c7b24bc3c72b5453c6c85b83c681a293c62e3cb3c5ca1ce3c5574c33c25b2ea3bf2fc8e3bee9de93bc887fb3bb55d013bac09353b96ef3c3b8bd6bf3b89a706
  | 6, 29 => 0x45d12b6045c9fd8a45c5595c45bf83da45b84c9645af286c45ac389c459f222c4577cf7b4534e87445346ccd4533c2fd451e8fc64515970044d6202944cb8dcb448d6ac744719f87445dfa5c443d8ae244140e1f43fd044743f6475a43e2731d43d436bd43c3d7be436bd2014364630c435ea38843507360434b765c4333f74f432e5a59430e69ca42c4432b4291a4b44289b1a8425daa344231c19d422bff74422162804217d3e241f4eb7641e567e541d916b041d4030741cdeb6541cac4ec41a164fc419a20aa4190d2e2417351d34168de9c41291f264121db5941203afb410df8c64104361b40e8112840c31a4640be178e40b75fd740a3cb2740a15d20
  | 6, 30 => 0x4bde83204bcc01154b943bc24b8b93ed4b88ae084b7ae4d54b6a75984b4888774b47af7f4b09d2d64ab575884a9a54b04a9022544a81f1214a7442d74a6f9eca4a4006ad4a3446654a14c88d49cdc3d049c6970749c4bea3497b6b8b49676960496258254960c7ca496079c749255ce24913df9f4902495348eff44c48b6993a48984702488f4f5d487592f9484d9bd4482cb03347cc72b747c7272b47ab832847a6e52c4795796a479317fe47768b2947658ffe47528696473a259e4731829247274a0e4721b4aa471d38f346f16f6e46e6942e46deb25146b70b6a46aabcd846964e54468bfd8e4682b9784675096f4674a0904662727b45fb897e45f8a230
  | 6, 31 => 0x51cc7de051c745e951bf807251b7859651937299516ffe5e5155fbb851516c3a5130786451063a1550f8ef0050bb42d350b76e32507a1db6507890c05075a55e505af56450248a4d501ceba050142aac500eb95a4ffbb0a84fe32ab64fd6ba444f97774a4f8f748b4f78d09e4f76c4784f31ea924f149f914efd562c4edd8d674ea5c1d64e7d5bc74e3252af4e0985a54df3afbc4de7904c4dd7c3f04dce35414dc261fe4dae37d44da40eb74d9a5bc74d43a6934d421deb4d1a6fcb4cdccb714cdc17044cd47bb24cc1dd954cb1d3ca4cae19fb4c6a25334c5df0c14c5b1eb24c554fef4c1cd1874c08b9c64c084ebf4bfe5c324bf5a8b14beceb304be6f89a
  | 6, 32 => 0x5a3c07cd5a2683a459f582a159cd611d59c9552b59a07f14598ac9b15930dfd8592b4e66592a59305925e49a58c2c1d358aea347589f075158823be25825d937581dd87658050f6957ea88d357e9fd6457cb494c57879518573854dd57329caa56f7ed5156f23da95640d1595631ebfe55c61700559e607055796b965577760e557599e6556c42da5545a25f5531f3f6553148695526c7d454f8218454de3bba54d7068154d4cd2b54c0fc1d54aba55b54936d7e5468e505542d488753e5627e53c6480b53b8db6f538dc1a85361f308535d4e58534a52cb5341758a5339aafb53287bb252f4eaa952ecb1a052ac0e9c52a07b15527432f6524b530051faddca
  | 6, 33 => 0x62b5914562ae20e262a159da62a10b1a6263021f6252667662514a8c61bde25461a6eeb3617d35c0615f69e9613bc100613317de612f399d60ecc76c60e7af5260c9b4736081bfba602456f15f93a43f5f086a635f0233405eea47e25e8aadc05e76783b5e71adac5e56aede5e4f37345e25fc245e12efbc5e0992105def88f05dc02d345dbc751a5d9f168e5d9c3d215d8cc61e5d85b3c35d80eef55d4c0bbf5d3a00375d36ce935d23e1c75d1bf10d5ccfc6885c3d17ca5c3cf9e25c3928615c2e06bc5c286c305c20556d5b64acdd5b36cc2b5b2cb2e85b020e7e5af41ba25ace94d05ab884715ab0ffad5a9360315a7c81455a7685095a6e6e0f5a4c891d
  | 6, 34 => 0x712a8a2270f3c2c770e86f157054bc746fc600a66fb8c0e06fa30fd06f432b406e8735136e695c1e6e59872f6e51a0d66e2039c16db6a9996d9df7706d919c116d91525b6d8852d26d5b13fd6d558c236d156ccf6ce054806beb41c36b25da126affbb636aeafe6e6abf08b16abd2cca6a4f2a076a24ecaf6a1643ab6a11ae6869e1ad2c69becc0d692f8e7c68f525f068efe65a68a3e62268929998687daf556840ca7d6830d7c967f8471c67eeeaff67c8ac21675473c5671a94da66621c88662dddda661f69626605665665b1a58265778e1464f48adc64b28cf264937ead6452fb8b641e077463df80e463cb6827632504bb63100b076306f3c562c69491
  | 6, 35 => 0x84b6c500849e93e983ef610a832aea1782f2b64582becce582bbe34382acd54a82aa225482673f068220998d82194e9b81b014f7803a18028038ba438017566e7fad1dd27ede1e997edd407b7ec0ff7e7e3765167cc6ea3e7c16549b7bf3dfe77ba980d87adf8b5c7ab839c07a3ddd457a1ea56379d83c8d79c5e3a5793c34997927b0e978ffeaff78d8b44378aad39d786c813378117dee77f2e1dd77c871d977b50fec77a1d3527799eb7e7798ff4d77653dd9771a605977083f7a76b67955763b82b57630b4ef761d50e2750c756574e5e2e473ea685b73dc42707375cb0b732740f072ab39cd7260cd77723a8e997236aae0720c833d71ccfa1071aaaa08
  | 6, 36 => 0x9fda11e39f9200769dc660a29cd69f219ca788aa9c2d58b79b4f2bf89b4be6b29af269909a9371e39a5ed95199f9d9ae996eb8109945740198f6382398e6d644980521f097e2d82197d6b4b9971611f8962ad0a99607182895a3fe90952e875b941a7a47939adaed9397ac4b9374ba769366c03e9324ac4e92e9cd3c921e7456920139bf91ff1b9891dad3a29196a9a69124d81990a490f7907cad79902e5cf98fbab9fe8fa9aced8eaa0cdc8e19aa5b8e03215d8de001b58dcee13f8d7b15a58d52ee138d2709cc8c3fd93e8bf7069b8be502f68b5449dc8b232c798b15de598af9e49788d6640a88cee9d288918ca28885dd37863b79fe8617b0ab85a11ffd
  | 6, 37 => 0xfdad46e2f4fea808f2aed550f03ee7b0eb517c56dfd6b6bfdc5c32b1d8d14173d8a98cf6cb9f6eafc9d29e29c78934ffc4c78f27c3853617c34f30c5bf7c2e7fbc341a3ebc2e2c96bb30b356ba8aa182b58920c4b4d9954eb36c08b9b2689874b235247fb10781b5ae9fea11ae4b9554acd150aaacbb2b3eab0add70aa94ad54aa2a8f34a808b09ea73dc831a73b8edba69766c2a65cbd91a62fc331a61f9100a520b712a4c78c70a4acf7f6a47580aba3e36651a2af3538a297e658a1bf333da117fd29a0682093a06666669fff0ec9
  | 7, 0 => 0x15ae83101505482014dbb9c014c4de30147be7e01477108013c57750139e04c0137ef83013687ad013413a4012f7ee8012f5043012bfb250128ad2701243556011bf5650102d2a900f76f0c00f5a16100ee8b4d00ea173500e7469500e27d8900e2391f00dc99ce00d0953200c3f25900bac62300b70c5c00b3c47100a9818500a7c6ee00a2c5df0099ccf90096acc00096413e008da7c1008cfc1800893e7f008879e40087a248007ee2ba007e69f100778f35006c52bb00675fbe006383f4005b7e8200593439005737070052ceff0051efa90034d428003348c6002b2f110029c466001b8a0c001b16a70019d6e60017e01600119e59000e76d2000c36ae
  | 7, 1 => 0x2981bea0296e28d0296727f0286a72202869fe8027bd05a02777a0a026ea727026c1cee02617bb0025f0a16025aed350257e54c02563d3302542ce0024980680244d23d0239feee02380c1d022e4f79022373e20219a9f10214f3e402128cb2021103cd02103d23020b73780203068d0202859a01fc9ca001f9b2f001f0b73b01de6dc901d99b5b01d88aac01d2adef01c804b901c6221c01bf9b6201bf244001b4e68301b3961701b2bbc701abda5701ab8b0601a086bb019f91060199027b018f70ca018a55850186b73f01845ec80182a1af018080cd0178706b016ede42016b068401692d4e01690add016773ce01647d240163c14c015ec927015ea000
  | 7, 2 => 0x3f073a603ef641303ef593303ebb95003e4cc7503e2193b03e0dc2503d29c6503cf727703cebb9d03cd2aeb03cb5a9603c8920503c042e003bf5d7f03bd15a103bd053e03bcbced03b209b603a5ebde03a34036039ba1a7039295020390747a038beab50388c5f603834f1a037db3df0375a64603732075036e9dc2036b0f7703611561035a9835035963be03575d90034873f7034772ad0346540b032768dc031f26f5031b1d610312b62f03102d750306f9d70301a7f80300bb3102fe454d02fcd71402f5986802ebdb1302ebb96e02eb356802e7cb8802e63bc202e4577e02deeb6b02bf770c02b9d9e002b6af6d02b4989902aee6e1029fa2ce0298b0c9
  | 7, 3 => 0x532ed0e052b86be052784ae052499760510e527050e81a9050d1d79050c090e05077ead05069c670502748e04fcfbd004fa635f04f86fb304f71fb704f5baf704ef397e04ed1b2104de62dd04de533304dd039604d98a5f04d4f5a304ce803304c6c08d04c1861d04be7ff504bc198c04b7b97204ad728a04ac423204a555a3049d5c0d0497b57d0491f6a5048d8e2a048cd1e204803a890479e07b0477d8e6046c31240465ed410464d5da045abd52045945350458c44f045002db044f3602044bcb6c0446faf704448e83043c69da04328c7404322b6f042b9e0004277225042674280420d4d7041cb63c0419971d040970c10408d5f00403da1b03fedac0
  | 7, 4 => 0x63fa57406304a340622c67e061c0fad06181810060f99d00609993706086d6405fc8f5d05f9478005f7936505f50a9a05f3aa8605ee28b805e8ae1905e5f70205df29bb05dd166205d9da2d05d61f1d05d1b82f05ce844a05cb4a7305c7307f05c5826e05bc092405b64a4f05b3255605b0940505afaf5105afa42305ad379e05ab985e05a8053e05a4d32c05a1d222059df1e2059d88b7059cb4b90594499f05941dc00591465e058d9939058cb060058c0fc10582ed45057f4378057afbfc057ad43b0579d9d605733d1e0572c39305710c64056ecae605685dc20563e9b30555b423055534be0554a88a054798d705446ea8053d2cfe0534e2820534c432
  | 7, 5 => 0x7f49f5107f31e4e07f1a2e207db534a07d5640507c3847707b4cab107a9031907a6cda3079d803e0795d590079547e907914a79078ebbd9077bd6c4076f9f030763a681076381270761ea9b075e4a7e075629c80754713b07500344074193bd07412a50073e9394073ac77207375c870727d00b0725b73b0717934e070f696a070d1f64070c636b0705993c06f9910a06f4b56206eeaa4606ece03206e55d5806e1ad2306e0e99606ddc26406d4eabb06c905fa06c821e906bac9e606b54a5f06b5260a06a46f4906a1db650694999c068657c70680244a06741323066e3867066d05a40663cab20662e729065a136a065982fe065932350648aa890646c35e
  | 7, 6 => 0x9905632098bd82a09862aa20981a490097d8b32097d02650979fbcf097444e109737d4d096ed826095d930e09557763094e9f7a09411825093e4fab093a70f809304975092d205e091c17790911d83408fbeb5808f8cd7008f6a6c908cdb9c508bc6b2208bb67ea08b2df4d0898e393088ff905088fbd980888e2c20881b9b8088157310880f0ba087f1495087ed4a8087e2266087c3a4d08751e690872d03f086f92b2086a423f08642a4708636df108631958084af7df084685d3083bdfb10838613a08308361082d8cd0082a18a108287c0408213aa1081c0fbf081a2e2208151cc008150704081416ca0810bcab080eac2108097ea30802bafe080257df
  | 7, 7 => 0xb6d5eaf0b69b7e00b622bfb0b520f6c0b4b42150b3878570b352d460b22d3e30b20302e0b1a19f10b17a8570b1137d50b06866b0afb671c0afb5b340af4b4c20aec66680aea437f0adeffad0ac141e70abb52970ab518a70ab24c890aa842e00aa64ec80aa295ce0aa1cf6f0a9877ef0a8fa1030a89388f0a8594550a8437b00a7ec05d0a799b270a6ca6a10a6c6c2f0a69dcc60a6985360a6657ab0a53710a0a52b0f70a4980480a42f3c60a3b3a230a39fae10a38a8630a35c9d40a31891e0a28ef950a22829a0a0efc2a0a0ce15909f8a4bf09f5da9909ecb1e509ea9f2c09e0a1f909cf614409bcb7a609b9811109b165ae09afa94709a2c02709920aa5
  | 7, 8 => 0xd2c11580d25ac260d212dbd0d0500550d00248f0cfd2cc40cfb97e70ce449ea0cdc13a40ccc9d1e0cbc47650cbb6c9f0cb3d92e0cada7eb0ca450180c9d33160c97c3bf0c95953e0c85445d0c73cdf30c6d5c400c6478680c64094a0c5970440c5208750c4d72c10c4a45f30c4914640c47c6040c469bcf0c411f800c343d250c2f2c490c2d7e930c29e4330c2415c40c2061530c1b74ee0c06adaf0c0570e90c032a530c0112380c0003ad0bfd219a0bfc4d1e0be312760be0784c0bd049da0bc7414e0bbc03c90bba46390bb74a2c0bb6f7c20bb6e90b0bb38c9d0bb218c00ba9f6be0ba3757e0ba04ff80b8bf4440b80616e0b7b404e0b76994d0b727821
  | 7, 9 => 0xefbaf850ef782930ef3ffbd0eefd4630edb46d40ed222f80ec838110ec803540ec709290eb583fd0eb52d9e0eaefcd10eaca5aa0ea667040e99a1800e94264b0e915f7d0e8d6f9c0e8a5f120e85c95c0e7e7af60e737f1a0e6a61b80e63d0910e5d4fdd0e5c5b400e549ecf0e5208340e48a3b50e45e9970e454ea10e3e5c9c0e3ddf870e3dc7bd0e38f3120e29660d0e1cadd00e0de66e0e0a47ee0dfeff2c0dfa34670df79e990df64a830df179d30decd2cb0de434880de396730ddfc3510dbb90030db7ee9e0dace2070da28c990d9cc75e0d97e71a0d96bff00d9330b00d74b6330d719c610d6bcdef0d517b5d0d4d44e70d46e3230d43b6420d327ebc
  | 7, 10 => 0x10e4390810e1b54510dd3d2610db258810cb988d10c3013610b5436910ad2a8010a76d04109938981095be7d10938e40108da6a0108d8f99108908a710867edf106d51ea1060e1e110511e9e104d72c1104430e51043352c10315dc7102acb1a101f2ec0101e1922101a104310173b451011dcf70ff731d50ff5ba5f0ff5aeae0ff058e20feb4c480fbfecdd0fb2dcfa0fad34240f9660a50f8e07bd0f87c50e0f864b8a0f8524e20f83c7230f7eee1a0f7ed6480f7d05cd0f79044e0f6f8e3a0f6f26a10f6f16f20f6de8a00f6995fe0f4003620f3dbb350f2e6ee60f2a6a210f15a9aa0f12103f0f0eaf9a0f0797ae0f045d680f035f090efce24b0efc754e
  | 7, 11 => 0x12ca6e3112c8584612c781ea12c57c0412ba657412ae90cc12a9ef4412a7bcec129edaf0129b48ab1296590712928b62128f78df128ecbe6128c3e4d128695691285f81712843a7d127f7e73127f4fa312573d7b124f974c123757ce12334baa1230a84e12273bc0122159ae120108051200120711fe08ff11f3e6e911f29e9511e9575811e315e011d5877b11cbe95e11c4762311c33ea711c2dcf811b16bb111b0a7a111af450a11abc4ba11ab53f0119d768811948809118ec6d6118b010e1174cf881168276311664cfc114facb11139f5721132ccff113121af1130385c1128667c1124a361111cc888111c21431117dd0e111613bb110a040411044eab
  | 7, 12 => 0x14c8f97714b9c89614b725df14b2e2ac14aac61114a4186214a4137114a275a71485999e1480d5b814805716147529c51471e043146a44721469b6f414694a7714620773145bb60214588b201454ee2e144bdc0f144bc7741429e893141915ee140bf1d714075b4213f9e0c413f678ca13f1169813f10e5c13efe0e813ecde4a13d49c8a13cbb29513c9d61613c5fb4313bae72813bac89313b3640213a6acc6139dd786139581c5138d6dd21389bca413824d711380ff1d13738a7a136e099e135a76841359545b133a61e1132fa7c9132f63ff132cc60b1320a11812f6714712f6010712f3dffc12e73f9012e6d62312df2e4d12ddf4da12db222912ccfbe2
  | 7, 13 => 0x175877661755679117526b55174f33b61747805617380b1717236dbb171f1b53171e37eb171823f41712e1611711f45717102f4916ffb89516f9709316de8dbc16dd750b16cba85216c9cced16bef94a16bd542a16adb56516aa642916989c641688d051167def19166fff6e1660b5c516608a141646e9d01641248016380698162e452d16246c301622dd1f16126a501610fd361604f17115fbd0a215f9367115ef3b7d15e377c815dce9a015ce6f9715c3139d15c20b6015b4362815a728d0159ce82b158e2f9a1580275a1556c85915494bdb153de29e152460b71521e71915146295151243bc150e7ac4150529df14fc7fc714f7a87014f25a9114edfb2a
  | 7, 14 => 0x1985cec21979ccdb1970e961195f7142195ac8e219557bf6195430ef194c2c81194bdd34194747a8193fd23b193b4e3219175a361910aed51906a84118ffa41018f3c53e18ef1f3c18ebfaa218e9d2de18dfe44c18da98c518d82a8f18c60da118c5ec9e18bd87ee18b50d0418b328d118b04ae718ad58c61897ec891893f1f2186b544318662c6c1864051b186270a0185de26f185769df183936071835a40e1831a28f182893f21827952b1822e965181b070117e0c98017db313117da5b2f17d115ac17cf166617bb55f217abe68e17a6be0b17a242191796f4e717944cd6178e417517894ed31785b1cc177aa3701772530017677673175ff20c175f0545
  | 7, 15 => 0x1befb9561be9d98c1be802401be0df221bdee6801bcdd4af1bc50b481bb46b501ba920661b9cdda81b727ceb1b6dcc731b68c5461b5122771b4452ce1b3246ed1b1bff701b160cf21b11308b1b0a13341afd7ad21af4b85e1ae8e2911ae697aa1ae027c61ad477bc1ad3c8d31ad0d29c1ac2e21a1aa9f2fa1aa2bbad1aa26ae11a9f56bc1a9bf6e21a96b0361a815da51a797c391a72087b1a6de3e41a6945e21a6462fb1a63faaa1a4e91a01a4be4551a4541511a44f7ee1a3c2b4c1a3be04a1a28bfaa1a1d938d1a180f001a17a0a91a07fc9d19eff1e219e971f819e1140b19e053e919c9ecc419bb7a8419a75d4419a136fb1999fa84199127c11985e13e
  | 7, 16 => 0x1ea94d791ea7d9be1e9e569b1e97c9f41e5bb36f1e5811101e51d26a1e40428b1e3baaf21e30d4b71e2b5c9f1e22a64b1e2122eb1e0f669a1e011ecb1dfa2dbf1deaf1981dd071ff1dcdec7f1dcc912e1dc370af1dc06ea81dbba9fd1db1645f1d8f1b501d8941701d8738fe1d73bbe31d628d421d5717841d51d2111d4008b81d3c1fca1d36f6811d2b0e951d28eddf1d2255351d1aa5b41d18c45e1d17c1491d0a7e641d00fb791cf245c11ce61ed31ce487bf1ccbe5641cc220b51cb63be31cb4b5841ca4505d1ca177911ca099f91c7e99841c77a3cd1c6cf6351c6b1fdc1c516d611c3f8d4c1c3b6a501c09b0ce1c04dbaa1bff6de21bf93f3c1bf27e00
  | 7, 17 => 0x20e38e7120de281120cd8d9920c372b520bbf72d20b8b6f820b4269720932dec2085f5412082a6d8207aa5dc206ea54a205ae05a205600e02054afe0205164ff2042a96a202aaab920273336201f995520185fec200a98432008145d1ff97c191ff45e761ff032d81ff00a3a1fec48c51fec3ca21fe9bad61fe8e02f1fdbb4b81fb08dc41fadf68e1fa11a141f9a1f091f97a24c1f88d6211f7cecd31f7782711f603dde1f5bf0791f49adf31f43a3a61f3465871f2f81ac1f2585e31f1967581f1954061f167ee81f12a94a1f0ffcc11f027abb1efdda831ef8c5f11ef74a491ef4b9cd1eedd42a1ee8a9621ee01e1e1ed2fd201ec386e81ebacf2c1eb808c0
  | 7, 18 => 0x237209ce236587272362913b234fd507234897c32347cb1223461286233bb4c42324b323230c3a5e2308a54c2304829622eef02022e904c122e640ba22e49b1322e15deb22ccdd3922c2d80822a4b8032297801a228d48e422868cae227542a82270e53d224f7d672249d606223e7f7f223b3d50223a6abd22326b1c2230007d222987a222218d6a221ef25722085cd82206619821eb5c6b21e344fa21e25c0321d921a021d29dd221cb574121b6f69f219b5063219624ca216dab45216bc71221691e142159e1fb2159244021508aca214ab4f7214293fe214159f4212f2307212abdb821284abe21262c6c21188326210eba39210a6ce62106afb621050c43
  | 7, 19 => 0x26b278b426adc14f2697529d2695e588264d110926478b872640a34426302751262a9ba1262a439826295a7f25fd6c6625f1902825da240d25d659ba25d05f8a25cfd79625cfd14625cc89e425b5c3d825b17485259ef4c1259aa1e4257a169a2576beb72575dd8925756db125755c462550cccd254db64b254bc6f6254a63d9252097e925152d092503815224fd935d24f9e80124f1b2c024ee712624e3c5b124cd15ce24bec92e24b84e6424b7cb7e24a7c58b248918cd246d8c552468a6e3245102ca243ef452243d8004242e0fc12427141e24172bc12412577f240fddc52408cbaa23fa0d1823d63a3b23ced62723c635a2238c48a4237f21c62373f413
  | 7, 20 => 0x29e35bf929d01d2629b5126d29a755e1299020dc298d538729855cab29677015295127f529505d85294bcc2d2942bf28293f176a29254cfc291fc20a291d68c42918c10c291582d92913515b28f7a0b528f5c35628f0752828c594e728c2c59c28c10bde28a6d26f289a80322896ca43289035c92887d194287ed7b32870ea8d28622fb32860830828222d1e2812b62628070e5a27f76a0a27e90cc127d23d1527bdcba827b1643227ad580e27a6726b279c6c5c27913575277c25292761ebba274d527c27499f952746351a273609e227272673270d8845270a70ab2701121326f4253926edfec126ebb37626cc7d9726c8647e26c808c326c70d9e26c34fd9
  | 7, 21 => 0x2cf9af9a2ce23deb2ccb237f2cc831c92cc467852cadb7d42c9b7bda2c970a0b2c86e31a2c80b3c62c7a8fbe2c720da02c715d0f2c6e12b62c65e99a2c5257fe2c2852ab2c2500742c21ac012c1c5ceb2c1b02522c101e462c03a3362bc559362ba2b65a2b9d39542b97e30e2b88c5f42b8096252b703e6b2b61998b2b51b73d2b4f3e9d2b0eddcd2b0cd2bf2b09b1fd2b0921fc2afb28382af75c202af716532af59f3b2ae62a562acd5f682ac6cba52ab5b6a62ab013ac2aabe6f02aa491eb2a96f3922a7fbb932a7d41262a717f752a6b71c72a5243042a4ef94c2a35653a2a22b86f2a1eb52c2a14890f2a05b3bb29f4bda629f1eba329ed77ec29e3906b
  | 7, 22 => 0x2f8a2f972f5f38ee2f3e57d52f2c9d2f2f2083ae2f09505f2efb69e82ef44eba2eebfcde2edfa7b92edf0cc52ed839ce2ebd77c92eb678e42ead3dec2eaa2e692ea8a6372ea53a372e9a2cd52e8eb0942e71f2332e70aaaa2e6d37292e62516c2e3ff8a32e3f5e1f2e3281d92e2c11b12e24c86d2e1e44a32e1801932e16f15a2e0cebf72e05dca92ded71ec2de23b292dd9362a2dd7725a2dd53e6d2dd0ab2b2dcef0fe2dc17c2f2dbc87172db87fa12db6319e2db440562db086d72da5f5a02d97da052d7f7fd22d79fcbf2d781cc92d75669a2d6a59d12d5606bb2d488af22d2f55ac2d28b1812d24b2b72d142e572d1357182d11ce702d0d6c902cfd4aa4
  | 7, 23 => 0x336e54e7336d564a335303e13350cd65334b4921332463763312bee833108175330f7dbf3307978d32ec0dd132e42dd232d5c7ec32d4d20732be51fc32bdb7a632b3406932ade1a332a056e93289ad013286c36532793f5b326cfd1b32661ba6326603de324b87ba3241e13a3239b17631d8604b31c7c46531b90e9831ad964f3194c67731861a9b3178534631760b5d31758fcb31758066314f706c314f6884313ae79c310eff1b310b5d50310a4e9730f45f9c30e9271430e26bdd30d7b9e83093cefb308e4439308891f6307aee65300e586b300989752ffc9fb92fdc41bc2fb3efc92fae777d2faaad752faa98382f9b74af2f994b5c2f94eb052f8e4b5c
  | 7, 24 => 0x37d6778237c74a0337c6a2f5379f29913748f7c437417e823735291c37226907371ecc763717f78b3715bbbc370761da36bfd34a36b83969369ac2c23689496c367b1eed3667bca936506a0036455b5136376bb436329b003630426036184ff73615d6273612518b361081de360873d43603b2d335f2015235d27ce135ca13c735c6e64a35bb3b8f35b9e70735b46bdf35b43e663599fdb03597d3c135800a79356e10f535416c8035370068353258b0352f7d32352072513514fd2334e15f1734da4a4234c7d20934a12b45344c7e42341eda77341b4408341ab53633f2f6b033ed69ce33c2b08c33b98e6e33a9b71f339d6eda3392df0133712e20336f0d3e
  | 7, 25 => 0x3c5af8a03c3fa6af3c39c3bd3c0b5e313c013ab43bfc92b53bf5d9603be4c5193bdce20e3bbbf3293bb037d73ba7e9a93b8bd6bf3b82a6503b819e3b3b5b97de3b58bedb3b4f31973b36212e3b35a44a3b1ba9d13b1150043b0dca533ae9a2de3ae729e03ad5428e3ac26f1a3a86acd93a6bc7d23a612f923a1e29523a13fad23a06710839f6fbd139da071b39d3114f39bb741039b750df39b048573989ea29398545d0398257e4397ee0ce3957745a393f9628393e319f390b3f0738fac48738ea3eaf38dfd9f738d5017f38cd99ee38c4222138c227b6389f6e06389f00a9389c402a389b13e0389a4b6a38925932387483bf3830bfaa3824240337f589bc
  | 7, 26 => 0x410aec9d4101b89b40e8112840b75fd740a2f182408fd2194088ffba407ff61540730a1d406b6ccf4054944a40548db34045aac4400196053ffbb56e3ff9cf7f3fe68b9d3fe46c413fd42d193fb60ed73fabe3873f8e86043f8d98223f6074983f4066223f40530f3f30152b3f2448493f1777c73f0d42533ee57aa03ee2d3bc3ecad5d63eb86abb3e988fa33e8115bc3e5082b33e4c405d3e2d43ae3e0ff62c3deb9d9b3deaf6f13de64eef3de11fe53dcb86993db5cdbf3d92345e3d8e96493d72d4743d5ddffd3d53ae393d3c82f13d2704c83d24b98c3d0dc6453cf514573ce341333cd353773caffa6a3ca6080f3c72c4213c6fa9de3c681a293c66e082
  | 7, 27 => 0x4686fa594674a090466e6c0046565f82463414c3462b72b5461fd29c45dfa30945d0d2cc4579d41e455f65224553487f4545de004534e8744533c2fd45159700450f819044ef270444e3dd7244c0a04e44b27bc4447456724467d3894461d290445ee2d844380505442ddc9144140e1f441134e243ec957043e2731d43e03a9943a9c214435c8b9f434b765c4344bb59432aa75942e6182742df8f2442d719ea42d4e40d42c09b8042b56f8a42ac6443424d8a0a4243fe354232b2a4422bab34421d77234217eaae4210129b41f4eb7641ecfc0a41e30ec841daa64c41d9026041c48e424152e9ab414166b441280a64412622dd411aa1294118408e4118123f
  | 7, 28 => 0x4bc5414a4ba82c244b9e512c4b95e9b54b8562604b6a75984b5f75d24b5c4bf54b59fdc64af699694af557544adfd7984adaa9b94ab9d94e4ab575884a9382d74a822bbc4a7da5df4a5b50a04a4a97b44a4464ad49fa8f6c49c6970749c0a85749a08cb0497816f0496a0e774967cfcb494abba6493e145148f95a0c48eff44c48b453af4890aee7488f31e14882eb8a487498034859aeef485537484851aeac484bb3e2484aefae48409e294836d1a1482cc28f482a2e3a481818c04816867247c7272b478ebb4f4786a17a476ab0ae474cd34a4745ee21473a259e4725b4bc46fbd59946e99dd746df8eff46deb25146bb0f9f46ba094146aad6be46951bf3
  | 7, 29 => 0x520359e751ff446251ff0c1451fc301751ed9bd151eac29e51df35c951a7caea5195c3055155fbb8514b7b2751468ceb5116926851063a1551044d37510176cd50d8b09e50bf4d9050bb42d35084e57e506d31d55063f8494fe5cc574fe3ee384fd7fcc44fcf392e4fc45a284f827de64f55cd1b4f3bbca84f1ca58b4f10326b4efd17c94ee9cb154ed5b40c4eb46b3e4e9358f24e87adce4e605ede4e390ca34e0985a54df5bc004def99d74dec7fc44de278164dd7c3f04dd529384dce35414da40eb74d6da7f54d5b18c64d219f0e4cfb265a4cdcb6364cc1dd954cb312494cac60824ca3bbd74c98d8da4c837b2c4c7fb7984c6b11054be6f89a4bde8320
  | 7, 30 => 0x588a408558886c615870ea2d586f8b4a58458ac9583e84ad58125a0e580a50c857ea88d357e12e73578491fb57814eed57404c0f56d441df56b03b83566d2d65565edfc45638667c55ff827455f0a0e955eec3f655d35ffd55cf835b557599e6555c5a18553d375154ffb09054de3bba54d79d4b54d4cd2b54c5cbc654c41baa548a359254841b4f54547237544c963a544590e45442369b544037145430a6135416900b54129c0753ec5d2953e8757d53cca9b853c3960753bbd8bf53a4cb90539eb1335399c1c2535e30bc533b04735335ca61531fce5c5309345652b7023e5281ba5d5269d1ed525f97e2525d31bb52311439521a52c1520e25c6520a6093
  | 7, 31 => 0x60b44e1e609e32786074b27c6065c0dc60527de66036268a5fbdbfe65f66caa85f3168b45f29c16d5eea3b0a5eda8fa35e7acc0c5e54da545e357b815defad355dd661045dcd0c165d9c3d215d7e6a075d4c0bbf5d36ce935d2eeebd5d1bda575cdfa2dc5cd1e5fb5cadc9235c91f97d5c4cfe5f5c3cef555c1c02bd5bf8cc555bed2dab5bc8356c5bc1592c5b64acdd5b642ff95b3a589e5b29f5365b00a8025aeb57535aea9bdd5ae527605ab884715a8556b45a48d90d5a475c075a251b105a187ce859e0f31e59d893af599ed681598c78eb59850f63596e66ac593d2794592f0a7358f4ec7458e7907558c044ae58b9dd7758a9ae1f589df7d2588c6167
  | 7, 32 => 0x6cac03016c59f9f16c2cba506bd479f16bbaf29f6ba130836b93c5fd6b1023fc6b0940126ad66e2d6ac3632c6a59b6976a11238d6a1000c169e1ad2c69becc0d69aa254d698a827a6958a5e2692f8e7c6903350d68cc980e6885202d687731446854eb556830d7c9680c298467948581677f9f1b673e7bfd66fb47ce66eb76fc663274456605665665ad9151656ea445651befe265129b3a64843afc6465363f641e07746407d7fd6403c7d263f364c063e8802a63a5283e637fbea36365025163093b0b6302545e62fffa4862fc802d62e5f7e2629131f0625c7c0f6247a22361e2780361d7f48561855887616a20b961410aa261269a6d610fba6560c2ef09
  | 7, 33 => 0x7d8fbbc17d8f92547d7f93d37c8d761f7c4a1da97c16549b7c0f6be27ba980d87b1c17377ad27f637a46a29779379de378b773ce7875707f786c81337853e95a77b288a6775a171b7740aedd76f68c4d76b67955766f8d5a763b82b575c10f307591b66c757ff3917576360b75243ea675177e6374fe41ca74f15f4073bd728d739c7a717356cda1733aee0b7313112e72d92a7a724320bb7205481b71796afa71532093710a37e76ff877666fdece196fc241446f99ac6f6f5ce8146f22813e6ee56dec6ed5b1356ec2e5c46ebec3af6e662f926e59872f6e567b066e46e3ba6e202e316de9ca796d919c116d878e386d5898ed6d56a3a36ccdabd26cc8e66f
  | 7, 34 => 0x965e07a2965357209641db97954a4bca952e064794f7c77c943aa7a09374ba7692580c65924cecba92354c4491e66e1b90bd514990898b469008cd818e77e2448e33ca8d8de758c68dd7e7058dacb8478d9065508d838c918cf853c28ced6e898c96e1bc8c0a01ca8b6e126c8b26262e8b094ad48ae2f8928a8a84408a80eaae89cb7f92894683e88901c30b88a5358288a21404889133d18820a8b787fbcda7875de59686b2a81b860f18f68603d78d85fa8102858e4d6a852eba85843313a3829c285782673f068203d1e3817edb9e80cf45548099abb0800cf33e7ffeb7c67ffab4ba7f6e784f7f637bff7f36515e7ed4d4667ea547557e61614c7e1128ef
  | 7, 35 => 0xd4c65110d2b9d639cfe0328acfdce6f4cc428bc9cae26cb4c9966efec75820f0c4c78f27c4a9e26bc34f30c5bf7c2e7fbf76a9a0bf764a6fbec0bba1bdf993c1bd38f12ebd0251ccbb255319b8a62ff9b61513a0b5e68053b4f582e6b4479d98b3876c63b012fad6aff2c5cdaebc6c0aae9fea11adacdb61ada11a4ead55be78ab21cbb8a8802c7aa76347eda73dc831a73b8edba56f7c9ba525f1bfa5194345a454ad2fa1bdc347a134a8a8a03e386e9f7525fa9f60d5099e9673cc9e90c4b49e0eedd49dc660a29dc637829da455389cb041bb9ca792c09c2d58b79ba792a79b34522c9b0063db9a9371e399f9d9ae994574019880d44d97e2d82196f7d6ec
  | 7, 36 => 0xf4fea808f2aed550e5be352ee0896adae04e1a76df5f1572de9487bedd9b7c26db9a624dd91969cbd6b72f47
  | 8, 0 => 0xa42f3c60995f44f0943025b0941182508ef728f08cb7c2908b2df4d08751e6908704478085ac2fe08534c2d083bdfb108151cc007db534a07b4cab1072c6bad070d1f6406f8386a06d8bb5e06b54a5f067413230663f4f906622d910609993705dd166205ccce9c05a4d32c0594499f0553ede7053d2cfe05388b2b052979fc0509004805077ead04ed1b2104bc198c045002db03e2193b03d3da2c039a88fb036d86c0031f26f50306f9d70300bb3102e7875102b6af6d029fa2ce02981bea027bd05a0278c6690255b34e0244d23d01dd19fd01c6221c01a14964014d5c9b01337d6000b3c47100abaf1400a7c6ee007e69f1006d4262001ce61d00119e59
  | 8, 1 => 0x1915384f1892fbea1835a40e175f054517587766174cc28b1697c6db1660b5c5165716b81639be8816246c301608fde415b43628159ce82b153de29e1537e35a14bcc3fc14694a77141cf30b13f1169813c9d616139186ee1366504412d15560127098d5120a572311dc556411d4468911b16bb111af450a116ed1ee114cb4ca1141ad8c1139f572111cc8881001fefb0ffbf76f0ff731d50f9660a50f6de8a00f5420f00f2deedb0ec838110eb9852f0eb52d9e0e454ea10e18f9840df126d40d327ebc0cb1ee700c397b8e0c1c71e00c0112380bc94cfa0bba46390b948e480b91a50f0b7278210b5661a40b4ca44f0b1a19f10b17a8570ac15e1d0a7ec05d
  | 8, 2 => 0x27499f95270a70ab269b3e89267a874326204e8d25d05f8a25cfd7962578780e24bc1c2b2466a9f924416eee241c4b3a2408cbaa23c635a22362913b2304829622e0b1c722d8c2a822d6458e223e7f7f22326b1c222987a222179ff6216dab45216bc71221674bb321608e3521508aca20f8d7c320c4ce572084ea0b2082a6d8206a0ecc20057a721fcfc3021f1954061eefd3471eda10a41ea94d791e417d661e0f669a1d76eb7e1d55713e1d2d90821d2255351d1e79a31d0a23181cc6a8471c90b5281c03a5991c01ec311bf1cb951bdca85b1ae027c61a7a62101a6945e21a6462fb1a62e3bb1a565d5e1a4be4551a1a2bb519954c7e19471e3b19433d45
  | 8, 3 => 0x443f21a3435c8b9f42c791df4152e9ab41280a6440db2cb5400196053e17cd5d3deaf6f13cd353773ca6080f3ba7e9a93ba0ed783b0177353989ea293975a9ea38febaf838c227b6389259323748f7c43716e09b36d2a9a2351848b134da4a4233ee6e0a33ed69ce336e54e733674fd03312bee83307978d32be51fc3265819b3238e2d231f81d9931d8604b31ca0a4d314f6884311676823010023a2ffc9fb92fda19832f0376c82eaa2e692df745652de23b292dd9362a2d2f55ac2c2852ab2b5512e52af59f3b2ac649ee2a7fbb9329e35bf929d01d2628fa07d828a6d26f288b6ad4280673ad27b1643227ad580e27a6726b277c2529276ea09e2761ebba
  | 8, 4 => 0x6469f9f4644161c662fffa4862fc802d62d204a062a4e8b4620debf36065c0dc5eec8f615e4981635d7e6a075d1bda575cddc5d45c6611d05bf8cc5558c044ae58a7318a58125a0e57404c0f57230e9556c051e15585b8cc555c5a185546d46054f6efd554de3bba54bc02fa54129c07539eb133537c16d8535e30bc52ed4de152e80b11520359e750bb42d3500343d34ffc9a014f6856904dce35414c98d8da4c4d5eac4b7d28004adaa9b94ac6ce5a49bf8538496c850a496a0e774901956d48b453af4898cf7e484bb3e248409e2948249bda481c74b747ea317f47baac1f479d2c4d46bb0f9f466e6c00462b72b545dfa309453402dd4515970044ef2704
  | 8, 5 => 0xf2aed550eaa926fee04e1a76dd9b7c26d91969cbc4a9e26bc1a3d61dc0591b5fbfb2f7e6b9e1d0efb73d1d06b1eccc9daf08d81cada11a4eac123c4ea73b8edb9e3d98e49dc637829c2d58b79af5039e9a5f3ccb996b5c519945740197d8bf3a96535720938bcea392a26a70924cecba90898b468de758c68c46edee88b2de588820a8b7865fe3e884b9ddf18289c11d80128c3c7f2e33277c4a1da97ba980d87b09364577c9f48877b288a6766f8d5a763b82b575380f3274fe41ca7268e42971da1b3271796afa6e662f926e567b066ce1b3e26cac03016c39094a6bbaf29f6a7624326871c4896855aed7681e8922646cb542
  | 9, 0 => 0xe04e1a76766f8d5a4dce354145159700400196053ca6080f2761ebba230482962082a6d81f1954060f6de8a00a7ec05d08751e690594499f029fa2ce
  | 10, 0 => 0x4dce3541
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc888888888888ff00aa00aa000000f0f0a0a0a0a0a0a0aaaaaaaaaaaaaaaaffff0000ffff0000fffafffa00000000cccccccccccccccca888a888a888a888
  | 0, 1 => 0xccc0ccc0ccc0ccc0ff00f000ff000000fff00000fff0000000000000ffffffffffffffff00000000fcc00000fcc00000ff00ff00ff008800f0f0f0f0f0f0f0f0
  | 0, 2 => 0xfff00000f0000000f000f00000000000ccc8ccc8ccc8ccc8ff00aa00ff000000ccc0ccc0cc00cc00ff00ff00ff00ff00eeeeaaaaaaaa00008888888888888888
  | 0, 3 => 0xf0f0f0f0f0fffff0000ffff0000ffffff00ff00ff000000f0f0f0f0f0f00000fff0fff000000000fccc0000fccc0000eccceccceccceccc3333333333333333
  | 0, 4 => 0xf0f00000f0000000ff00aa00f0000000f0f0a0a000000000555555555555fffffcf0fcf000000000fcf00000fcf00000aa88aa88aa88aa885777577757775777
  | 0, 5 => 0xfcc0fcc0000000003333777777777777ff00aa00aa00aa00fff00000ff000000ff00ff0000000000a8a8a8a8a8a8a8a8aaaaaaaaaaaa0000ff00f00000000000
  | 0, 6 => 0xffffa0a0a0a0a0a0ffccffcc00000000f0f00000f0f0000000ff5fff00ff5ffffffa0000fffa0000fc00fc00fc00fc00fff0000000000000f000f000f0000000
  | 0, 7 => 0x333033303330333ffff0000a0a00000fcf8fcf800000000f000f000f000f000fcf0fcf0fc00fc00fc00fc0000000000ff00ff00a000a0000f0f0f0fffffffff
  | 0, 8 => 0xcccccccc88888888aaaaaaaa00000000f0f0f0f0f000f0005555555555555555f8c8f8c8f8c8f8c8cc00cc00cc00cc00c0c0c0c0c0c0c0c00303ffff0303ffff
  | 0, 9 => 0xffffaaaa00000000ffff0000fafa0000ff00ff00f000f000f0f0f0f000000000ff00ff00aa000000f0f0f0f0f0a0f000ffff888800000000ffffaaaaaaaa0000
  | 0, 10 => 0x11ff11ff11ff11ffcccc8888cccc8888ffc00000ffc000000f0f0fff0f0f0fffffffffff000000ffff000000ff000000f0f0f000f0f0f0000000ffff5555ffff
  | 0, 11 => 0xff00ff0fffffff3000300030003000ffcc0000ffcc000033cc33cc33cc33ccfffffa0000000000ffffffffffff00000f0f0f0f0f0f0f0feeeeeeee00000000
  | 0, 12 => 0xfffff0f000000000f0c0f0c0f0c0f0c0ff00ff0033000000f0f0f0f030300000eeee0000aaaa0000f5f0f5f000000000ffffff0000000000ffff000000000000
  | 0, 13 => 0xfe00fe00fe00fe00e0e0e0e0e0e0e0e0000fffff000fffffffffaaaaffff0000ee00ee00ee00ee00ffffa0a000000000f0f0a0a0f0f00000ffffaaaa33330000
  | 0, 14 => 0x3f003fffffffffffaaffaa00000000cccccccccc88cc88aa00aa00aa00aa00ffff3333000000005555aaaa5555aaaaffffffffaaaaaaaaffff0000f0f00000
  | 0, 15 => 0xee88ee88ee88ee88ffc0f000ffc0f000ffffaa00aaaa00009999999999999999ffffffff888888880fff0fff0fff0fff00ff00ff00f000f0f0f0f0f0f0000000
  | 1, 0 => 0xff00aa00ff00aa00fcfcfcfc00000000faaafaaafaaafaaaa000a000a000a000f0f0a0a0f0f0a0a0ccccc8c8ccccc8c8aaaa0000aaaa0000eeee0000eeee0000
  | 1, 1 => 0xfcccfccc00000000ec00ec00a000a000fcf0fcf0fcf0f0f0ffffaaaaaaaaaaaa00ff00ff00fffffffffff0f0fffff000a4a4a4a4a4a4a4a4f0f0e0e0f0f0e0e0
  | 1, 2 => 0xffff00000000fffff0f0f0f0f0f0fffffff00000f0f000005555777755557777ecc0ecc0ecc0ecc0ff00f000ff00f0000f0fffff0f0fffffeeeeeeeeeeeeeeee
  | 1, 3 => 0xff00f000f000f000f0f0a0a0f0f08080ff00ff00aa00aa00cccccccc00000000aaaaaaaa88888888f500f500f500f500fcc0fcc0fcc0fcc0ffff0000f0000000
  | 1, 4 => 0xfcccfcccfcccfcccc000c000c000c00000000f0fffffffff00ff00ffff00ff00ffffffffaaaa0000ffc0ffc00000000066666666666666666666666600000000
  | 1, 5 => 0xf0f0f00000000000cccc0000cccc0000ccc8c8c8ccc8c8c8aaaa5555aaaa5555cccc888800000000ff00ff0000f000f0ffff3333ffff00003333333377777777
  | 1, 6 => 0xf0000000f0000000cccc000000000000fc00f000fc00f000f0f0f0f0f080f080ff00ff00cc00cc00ff00aa0000000000f0f0f0f0f000a000fffffffff0f0f0f0
  | 1, 7 => 0xffffffffffff7070707070707070fcf00000f0f00000f0f0f0f0a0a0a0a0cccc3333cccc3333aaaaaa00aaaaaa00fffc0000ff000000fff0f000fff0f000
  | 1, 8 => 0xff00a000a000a000fff0ff0000000000ff00ff00ff000f00fffff000f000f000aa55aa55aa55aa550f0f0f0f0fff0fff0f0ff0f00f0ff0f0fc00f000f000f000
  | 1, 9 => 0xfff0f0f000000000fc00fc00a800a800ffcc0000fccc0000fcf0f0f0fcf0f0f0ff00000000000000f0f0f000f000f000c8c8c8c8c8c8c8c8a0a0a0a0a0a0a0a0
  | 1, 10 => 0xa8a0a8a0a8a0a8a0ffffcccc00000000aaaaaaaaaaaa8888eeeeeeee88888888fffff00000000000ff00ff00aa008800f0f0f0f0a0a08080ff88ff8888888888
  | 1, 11 => 0xff00ff00ff00ff5577557755775577f0f0a0a0a0a00000aaaa8888aaaa8888fff0f0f0ff000000ffff0000aaaa0000ff00ff00f0000000e000e000e000e000
  | 1, 12 => 0xf0e0f000f0e0f000ffeeff0000000000ee000000ee000000f8f8f8f8f8f8f8f8ff880000ff880000ffff333333333333aaa8aaa8aaa8aaa8f0f0f0f0f0f0c0c0
  | 1, 13 => 0xf0f0f0f0f0a0f0a0f800f800f800f800fcfc0000fcfc0000fffffff000000000ffff0000ff000000f0f0f000f00000000ff00ff00ff00ff0fcfc000000000000
  | 1, 14 => 0xff00ff00ee00cc00ffffffff3333cccc3333cccc3333ccccffccff0000000000fcc8fcc8fcc8fcc8cc88cc88cc88cc88ffea0000ffea0000ff88ff88ff88ff88
  | 1, 15 => 0xfff0fff0fff00000f0f0a000f0f00000cfffcfffcfffcffff550f550f550f550fff8fff800000000f0f0f0f0a0a00000ecececec00000000ff0000ffff0000ff
  | 2, 0 => 0xff11ff11ff11ff1155555555ffffffffffccfcccffccfccccc00c000cc00c000fff0fcf000000000f0f0f0f0f0f08080fff80000fff80000ffaaffaacc88cc88
  | 2, 1 => 0xf0c00000f0c00000ffc00000f0c0000000005f5ffffffffff0c0f0c0f080f080ffffa0a0ffff0000ff00ff00ee000000ff00ff00ee00ee00ffffaaaaff000000
  | 2, 2 => 0xff00a000ff000000fffff0c0000000000f0f0f0f0f0f3f3feeeee0e0eeeee0e0ffff0000a8a80000eeccaa00eeccaa00ffffaaaaffff88883333777733337777
  | 2, 3 => 0x3333ffffffffffffa8a8a8a8a888a888ee00aa00ee00aa00e0e0a0a0e0e0a0a0fff0ffa000000000aaaaaa00aaaa0000ffaaffaafaaafaaaaa00aa00a000a000
  | 2, 4 => 0xcccccc00cccccc00aaaaaa88aaaaaa88ffccccccffcccccccc000000cc000000ffff0000e0e00000ffffff0f00000000ffffaa00aa00aa00fc00fc00f000f000
  | 2, 5 => 0xff03ff03ff03ff03ff00ff0000ff00ffffff0000eeee00000000ffffffff0000ec00ec00ec00ec00ff00ff00ff00cc00ffc3ffc3ffc3ffc3c3c3c3c3c3c3c3c3
  | 2, 6 => 0xff00f000f0000000e0e0e0e0e0e0000000ffffff00ffffffff00ff00f000ff00cc33cc33cc33cc33ff00ff00f000c000fcc0fcc0f000f000f050f050f000f000
  | 2, 7 => 0x7777777777777777ffcc0000ff880000f0c0f000f0c0f000eeeeeeeeaaaaaaaaf888f888f888f888ff00f000ff00c000fcfcf0f000000000fcfc0000fc000000
  | 2, 8 => 0xfff0f0f0fff0f0f0fffafff000000000fff0fff0fff0fff0fff0fff0f0f0f0f0ccccccccc8c8c8c8cccccccccccc8888ffffaa0000000000000f0f0fffffffff
  | 2, 9 => 0xffffff00ff00ff00fcfcfcfcfcfcfcfcfff0fff0aaa000000000cccccccccccceeeeaaaaeeeeaaaaf0f00000a0a000000000ffff0fffffff0f0f0f0f0f0f0000
  | 2, 10 => 0xf0f00f0ff0f00f0faaaaaaaa55555555ffc0ffc0ffc0c0c0ff00a000ff00a000fffffc00000000005a5a5a5a5a5a5a5aff88ff88ff880000000000ffffffffff
  | 2, 11 => 0xff88ff8800000000f0c0f0c0f000f000ff00ff00fc000000fcc0f000fcc0f000f5f5f0f000000000e0e00000e0e00000cccccccc33333333cccc000033330000
  | 2, 12 => 0xf000a000f000a00055555555aaaaaaaafff88888fff88888fafa0000fafa0000fffaffaa00000000fcf0fcf0fcf0fcf0ffccffccffccffccffff0000ff880000
  | 2, 13 => 0x33333333ccccccccccccccccddddddddffccffccffccccccff00ee00ff000000eeee000000000000fffff0f0fffff0f0f0f0000000000000ccc8ccc888888888
  | 2, 14 => 0xffffff8888888888eeeeaaaaaaaaaaaaf8f8f8f8f800f800a8a8a8a888888888030fffff030fffffff00ff0088008800a5a5a5a5a5a5a5a5ee00e000ee00e000
  | 2, 15 => 0xff003300ff000000ffc0ffc0ffc0ffc0ffffffffffffccccf0f0f000f0f00000ff008800ff008800ffffccccffffccccf0f0f0c0f0f0f0c0eaeaeaeaeaeaeaea
  | 3, 0 => 0xf3f0f3f0f3f0f3ffcfc0000f8f80000ffffffffffff8888ffff303000000000000055550000fffffcfcfcfcfcfcccccc0c0c0c0c0c00000cccc000088880000
  | 3, 1 => 0xfafafafaaaaaaaaaa0a0a0a000000000fffcfffcccccccccccc0ccc000000000fc50fc50fc50fc50ffccffccaa88aa88eeeeaaaa00000000fca8fca8fca8fca8
  | 3, 2 => 0xfefe0000f0f00000ffff00000000aaaaaa88aa88aa888888fffffffffff00000ff00ff55ff00ff55e0c0e0c0e0c0e0c0f00ff00ff00ff00f033f033f033f033f
  | 3, 3 => 0xffff0000fff00000fff0aaa000000000ffc0ffc0aa800000ffffff00ffff000000ff00ffffffffffeeeeeeeeeeee000055550000ffff0000a00fa00fa00fa00f
  | 3, 4 => 0x333733373337333703ff03ff03ff03ffffff888888888888fc00fc00fc00cc003f3f3f3f3f3f3f3feeeaeeeaeeeaeeeafffa0000aaaa0000ffffffff99999999
  | 3, 5 => 0x3c3c3c3c3c3c3c3c3c003c003c003c00f8f88888f8f88888fffcfffc00000000eeeaeeea000000000ffa0ffa0ffa0ffaf005f005f005f005ff00ff0030003000
  | 3, 6 => 0xffff333333330000000000000000ffff5555000000000000ffff00000000ff00f0f0f0f0f0f05050cccccccccccc0000f555f555f555f5555550555055505550
  | 3, 7 => 0xcccc0000ccccffffffffff00ff000f0f0f0f0f000f00aaaaffffffff00005ff05ff05ff05ff0fff3fff300000000ffffff00f0f0f000ece0ece0ece0ece0
  | 3, 8 => 0xffff0000aaff0000ffffffffaa00aa00ffffaa00ffff0000ffff8888ffff88880077007700770077aaaaffffaaaafffffffcff00fffcff00ccccffffccccffff
  | 3, 9 => 0x3030303ffffffffffffff00ffffff0013ff13ff13ff13fffcfcfcfcf8f8f8f800ff0fff00ff0fffcccceeee0000000000ff00ff00330033ffffffaaffffffaa
  | 3, 10 => 0xffffffaa00000000fefe0000fcfc0000ffff8a8affff8a8a0505050505050505ffffbbbbffff0000ffaaffaaaaaaaaaaaaaaababaaaaababccccc8c888888888
  | 3, 11 => 0xffffffff0a0a0a0aff0aff0aff0aff0affaaffaaffaaffaaff550000ff550000f0f0f0fff0f0ffff00ff00ff00ff00000033ffff0033fffffafaaaaafafaaaaa
  | 3, 12 => 0xff00ff00a800a800f050f050f050f050fffffcfc00000000000f000fffffffff00000000ffffaaaaf0f0f0a0f0f0a0a00000000077777777f5f5f5f500000000
  | 3, 13 => 0xfffc0000f0f00000ff00ff00ffffff0000000000ff00ff00eeee8888eeee8888ffffffffffaa00003030303030303030ffffaaaaffffaaaaffc8ffc8ff88ff88
  | 3, 14 => 0xececececececececcc00cc000000000030f030f030f030f0fefef0f0fefef0f0f0f0f0f0f8f8f8f8fa00fa00fa00fa00f0f0f0f0f0c0f0c03333000033330000
  | 3, 15 => 0xff00ff00ff00ffffffffeeeeffff0000f0f0f0f0a000a000f0f0f0a0f0f0f0a0ffffff00fffff000eccc0000eccc0000ffff0000ffff5500aaa8a8a8aaa8a8a8
  | 4, 0 => 0xffffffff00ff00ffff00ff00ffffffff7777000077770000ccffccffccffccffeeec0000eeec00000f0f0f0f0a000a00f3f3f3f3f3f3f3f3cfcfcfcfcfcfcfcf
  | 4, 1 => 0xffff0a0affff0a0a0f0f0a0a0f0f0a0afafafafafafafafaff00fc00ff00f00000ff05ff00ff05ffffffffff000000cc00cc00cc00cc00cc00000000fffff0f0
  | 4, 2 => 0x505050505050505000ff00ff00f00000ff00bb00ff00bb00ffaaaaaaffaaaaaaffc0ff00ffc0ff00ffffff00ffffaa00ff000000aa000000ffffffffcccccccc
  | 4, 3 => 0xff000000f0000000ffffffff88008800dddd0000ffff0000fffc0000fffc0000fffff000fffff000ff50ff50ff50ff50fffffffff0f00000f5f5f5f5f5f5f5f5
  | 4, 4 => 0xfff0fff0ffffffff030f030fffffffffffff00ffffff00fffff0ff00fff0ff00f8f8f0f0f8f8f0f0aabbaaaaaabbaaaaa8a80000a8a80000aaaaaaaaaa00aa00
  | 4, 5 => 0xfaa0faa0faa0faa0f0f0f0f00000000ffcc0000ff000000fff3fff3fff3fff35555ffff5555fffffffffafa00000000ff00ff00fc00fc00aaaaaaaaa8a8a8a8
  | 4, 6 => 0xfafaaaaaf0f0000011111111ffffffff0000000055555555ff0fff0fff0fff0f0000ffff00ffffffff00ff00ffc0ffc0ffccaa88ffccaa88ffffffff000000f0
  | 4, 7 => 0xffff8888ffff0000ffc8ffc8ffc8ffc8ff88ff88ff00ff00afaaafaaafaaafaa01010101ffffffff000000000f0fffffffffffff555555555555555500000000
  | 4, 8 => 0xffffffff00a000a000005555ffffffffffffffff02020202f0f0f0f0fcfcfcfcffff0000ffff55ffffaafaaaffaafaaaffffffffaa000000ffeeffee00000000
  | 4, 9 => 0xff88ff88f888f888fcfc0000f0f00000fff0ff00f0f00000ffffeeee00000000aabbaabbaabbaabbffff0000ecec0000ffffff00ffaaff00ff00ff00ff00c000
  | 4, 10 => 0xfff00000faf000005500550055005500ffffffcc00000000ff00ff0fff00ff0fffffffff11111111ffffffff0000ccccfff8fff8fff8fff8ff00f300ff00f300
  | 4, 11 => 0xff88ff88ff888888f0f0f0f0f0f0a0a0ffccffccaa880000ff003300ff003300ababababababababffffa0a0ffffa0a0ff55ff55ff55ff557777777700000000
  | 4, 12 => 0xff500000ff500000ffffffff88888800cccccc88cccccc88ff00ff00ff0033003700370037003700fefe0000fefe0000ffff000033330000ff003000ff003000
  | 4, 13 => 0xffff3333ffff3333ffffffff000f000fffffffff88880000ff88ff00ff88ff00fff0f0f0f0f0f0f0ffffaa00ffffaa00f0f0f0f0f0f0fafaf0f0fcfcf0f0fcfc
  | 4, 14 => 0xccccffff00000000fffff0f0ffff0000cccc0000ccccffff000000000000f0f0ff00fa00ff00fa00eecc0000eecc0000ffffffff00005555aaabaaabaaabaaab
  | 4, 15 => 0xf0f1f0f1f0f1f0f1ffffffffffff5555ccc00000ccc000000000555555555555f0f0f0f02020202000ff000000ff00000000ff000000ff0000000000fff0fff0
  | 5, 0 => 0xaaffff00aaffffe0e0e0e0e0e0c0c0ffffffccffffccccffff0000fcfc0000f0f0f0f0c0c0c0c0ffff88aaffff88aa00330033fffffffff0f0f000f0a0f000
  | 5, 1 => 0xffffffff003f003feeeeecec00000000eeeeeeaaeeeeeeaa00007777000077770000000000ff00fff0f0f0f0e0e00000ff55ff5500000000000f000f000f000f
  | 5, 2 => 0xcccc0000ffff0000f0f0f0f0f0fff0fff0faf0faf0f0f0f00f0f0f0f0a0a0a0affff0000ffffcc000000ffff55ffffffffff0000ffffffff88ff88ff88ff88ff
  | 5, 3 => 0xff50ff5000000000ff80ff80ff80ff80ff00ff0fff0fff0ff0f0f0f00f0f0f0fffff333300003333ffffffff333333333333333300000000fffffffffffff0f0
  | 5, 4 => 0xffffffff80808080f0f0a000f0f0a000f0f0f0f0a0000000ffcc0000eecc00005454545454545454ffffffff0f0f0f0fff00ff00ff55ff55f0f0fffff0f0ffff
  | 5, 5 => 0x505555505055555fffafffafffafffaaf00aa00af00aa00ffffffffaaaa8888ffaa0000ffaa000000ff00ff00000000fcf0fcf0fcf0cc00ffff8880ffff8880
  | 5, 6 => 0x88888888ffffffffff00ff00e000e000f8f8f8f8f0f0f0f0f0f0f0f0303030305757575757575757ff00ffffff00ffff1313131313131313ccccffffcccccccc
  | 5, 7 => 0xffff00aaffff00aaf0f3f0f3f0f3f0f3fcfcfcfcfcccfccc000000000fff0fffffffffff03030303ffa0ffa0a0a0a0a00f0f5f5f0f0f5f5faaaaaaaaaa88aa88
  | 5, 8 => 0xfcfcfcfcccccccccfffff8f8fffff8f8f8f80000f8f80000ffff0000ffffccccccccccccffffffff00000000ccccccccffffc8c8ffffc8c87700770077007700
  | 5, 9 => 0xffeeffccaaaa0000ffccffff00000000aaaaa8a8aaaaa8a8ee00ee00ec00ec000faf0faf0faf0faf88008800ffffffffffffffff1313131301ff01ff01ff01ff
  | 5, 10 => 0xffff3f3f00000000fffffff0ffff0000aaaaaa88aa88aa88ffff1111ffff11118888ffff8888ffffff00fa00aa00aa00ffffffffaa880000e0c0e0c0a000a000
  | 5, 11 => 0xeecceecceecceecc33ff33ff33ff33fff5f50000f0f00000f5f0f5f0f5f0f5f0a0aaa0aaa0aaa0aaf0e0e0e0f0e0e0e000000000ffccffccfafafafaeaeaeaea
  | 5, 12 => 0xfffffffffff0fff0fffaff00fffaff00c0ffc0ffc0ffc0ffcccccccc888800000f0c0f0c0f0c0f0cff00f000ff00a000ffcceeccffcceecc0f0f0f0f5f5fffff
  | 5, 13 => 0xf0f0f0ff0f0f0f000440044004400443333ffff3333fffff0f0f0f0e0e0e0e0ffffffff0000ffff0000ffff0000ccccfcccfcccf000f000aaaaaaaaffff0000
  | 5, 14 => 0xffff0000ffaa00005555ffff00000000ccaaccaaccaaccaaff00ff003f003f00bbbbbbbbbbbbbbbbf0f0f0f0f5f5ffff000000005555fffff0f0f5f0f0f0f5f0
  | 5, 15 => 0xf0c0f080f0c0f08070f070f070f070f0e0e0e0e0a0a0a0a0ffeaffeaffeaffeafffafafa000000000f000f000f000f00ffffffff00000f0ff7f70000f7f70000
  | 6, 0 => 0xffffffff8888ccccff80ff00ff80ff00eeeeeeeeeeeeaaaaf8f0f8f0f8f0f8f0aaffaaffaaffaafffff0fff0ff00ff005544554455445544fecc0000fecc0000
  | 6, 1 => 0xff00ee00ff00cc00ffff0000fefe0000ffaaffaaffaa0000f0f0f0f0fffffffffffaff0000000000ffff0000888800000000fcfc0000fcfc5f5f5f5f5f5f5f5f
  | 6, 2 => 0xfcf0fcf0f0f0f0f0ff00ff00aa00ff00fcf8fcf8fcf8fcf8a8aaa8aaa8aaa8aaffff0000f8f80000cc00cccccc00ccccaaeeaaeeaaeeaaee00aa00aa00aa00aa
  | 6, 3 => 0xff003300ff0033ffffeeeeffffeeee00000000fffafffa11111111111111111111ffff1111fffffcfca8a8fcfca8a8aa88aaaaaa88aaaaee00ee00ff00ff00
  | 6, 4 => 0xfcfc0000ecec0000ffccffcceecceecccc00cc0088008800ff00ff003300ff00f0faf0faf0faf0faffff0303ffff0f0feee0eee0eee0eee0ffffffffaa008800
  | 6, 5 => 0xee00aa00ee00aaffffffff11115555ffffffff00330033a0f0a0f0a0f0a0f0ffffffffffffaaaaff888888ff888888ff88f080ff88f08077ff77ff00000000
  | 6, 6 => 0xccccccccc0c0c0c0ffff0f0fffff0f0f00ff55ff00ff55fffcfcfcfcfc00fc00fffff0f0f0f00000ffffffffa0a00000cccc8888c8c88888fffafffaf0f0f0f0
  | 6, 7 => 0xaa888888aa888888fcfcfcfcf0f0f0f000050005000500050000f0f00000f0f00000ffff00003333f500f500f000f0003377337733773377aaafaaafaaafaaaf
  | 6, 8 => 0x333300003333fafafafafa00fa00aaaaaaaaaa8888880000555500005555eecceeccccccccccafafaaaaafafaaaa0a0a0a0a0a0a0a0affccff00ffccff00
  | 6, 9 => 0xffff0000ffffff0000000000ffff0000eeeecccceeeecccc8888000088880000f0f0f000f0f0f0f0fffffffffafaf0f0c0ccc0ccc0ccc0cc003f003f003f003f
  | 6, 10 => 0xfff0fff0fff0f0f0f4f0f4f0f4f0f4f0fffffcfcf0f0f0f0ffffffff11001100ffff0000aa00000000fc00fc00f000f0fffff0f0f0f0f0f0f5f0f0f0f5f0f0f0
  | 6, 11 => 0xfafafafac8c8c8c8ee00ee0000000000eeeeeeeeccccccccfff0fff0faf0faf0f000f000a000a000fe00fc00fe00fc0000330033003300330f0f0f0f0f0f5f5f
  | 6, 12 => 0xf0f0c0c0f0f0c0c0fcf0fcf0f8f0f8f000000fffffffffffffffe0e0000000000aff0aff0aff0afff0f0f0f0f0f0f3f3fff0fff0f000f000ffffffffeeeeeeee
  | 6, 13 => 0xffff0000ffff5555fffffffffc00fc00cccc8800cccc8800fcf0fc00fcf0fc00cceecceecceecceeff00ff00ff00f000ffffeeeeffffcccccccc8888cccc0000
  | 6, 14 => 0xffeeaaaa00000000ddddddddddddddddffffffff03330333f080f080f080f080ececececa0a0a0a0000000ff000000ffffffffff00aa00aaaaaaaaaaa0a0a0a0
  | 6, 15 => 0xffffffff0000aaaa0000ffff00000000f0f0f0a0f0f0f000f8f8f8f8f8f80000fffcfffcfffcfffcffccff88ffccff88cc008800cc008800cccc88cccccc88cc
  | 7, 0 => 0xff00f000f000f0a8a8a8a8a8a88888ff00ffccff00ffccffff0000ffff0f0fffffffffff000000fff00000ffa00000ffcc0000aa880000ff00f800ff00f800
  | 7, 1 => 0xfffff0f0fff0f0f0cccc0000ffcc0000eeeeffff00000000000f0f0f000f0f0f1133113311331133ffffaaaaffaaaaaaaaaa0000aa000000ff00ff00fa000000
  | 7, 2 => 0xfcf0f8f0fcf0f8f02222222222222222ff00cc00ff00cc00fcfcccccfcfcccccffffffffcccc0000ff8aff8aff8aff8a00000000eeeeeeeeccc0cc00ccc0cc00
  | 7, 3 => 0xececa0a0ececa0a0ff00ff00ff00fc0000000000ccccffff00fc00fc00fc00fcffffffffffffff00f0fff0fff0fff0ffc0f0c0f0c0f0c0f0ffff8800ffff8800
  | 7, 4 => 0xff00fc00ff00fcffffffff3333000000ff00aa00ff00aa0000eeee0000eeeee8e8e8e8e8e8e8e83333333322222222f5f50000f5f50000ffffcc00ffffcc00
  | 7, 5 => 0xffffffffffccffcc0000ffee0000ffeefcf8fcf8fcf0fcf0f0f03030f0f03030ffffee00ffffee00fffff5f500000000a800a800a800a800fefafefafefafefa
  | 7, 6 => 0xffcfffcf00000000cccccccccc00cc00fc00fc00fc000000070707070707070755ff0000ffff0000f8f8a8a8f8f8a8a8ffffffffa0a0a0a0ccccffff0000ffff
  | 7, 7 => 0x55aa55aa55aa55aa03030303030303030000000055ffffffaaaaffff0000fffff0f0f050f0f0f050f0f0f0f0f0fcf0fcccccddddccccddddffaaff00ffaaff00
  | 7, 8 => 0xff00fc00ff00fc00a0f0f0f0a0f0f0f0f0f0f0f0e0e0c0c0fffafffaaaaaaaaa50ff50ff50ff50ff00ff00ff00ff33fff0f0f5f5f0f0f5f555ff55ff55ff55ff
  | 7, 9 => 0xfffffcfccccccccc000000000f0f0f0ff0e0f0e0f0e0f0e0ee00ee00aa00aa0011ff55ff11ff55ffffffffffffffcc00ff555555ff5555555555000055550000
  | 7, 10 => 0x5f505f505f505f50fffffffff0f0f000ffffffff03000300ccccc0c000000000ff88aa88ff88aa88aaaa0000ffffffffaaaaaaaa80808080ff00ff00ff00aa00
  | 7, 11 => 0xccccddddddddddddffff0033ffff0033ffccffcccccccccc0f0f0f0f5f5f5f5ffcfc0000fcf00000aaaa0000000000005555555557575757fc0cfc0cfc0cfc0c
  | 7, 12 => 0xf0c0f0c0f0f0f0f000ff00ff00ff0fffffff0003ffff0003f555f55500000000ff40ff40ff40ff400055005500550055333f333f333f333fffc0f0c0ffc0f0c0
  | 7, 13 => 0xfcfcf0f0fcfcf0f0fff0aaa0fff0aaa0eeaaeeaaeeaaeeaaffffffff008800880f0f5fff0f0f5fff0e0c0e0c0e0c0e0caaaa8888aaaa0000fccc0000f0000000
  | 7, 14 => 0x5555555555445544333333333333000000ff00ff00aa00aa4444444444444444aaaaaaaaa0a00000fef0fef0fef0fef0ff00ff00ff00ee00f5f5f5f5f0f0f0f0
  | 7, 15 => 0x80ff80ff80ff80fffeccfeccfeccfeccccccccccccc8ccc8ffffffff0f0f000000ff03ff00ff03fffffffffff000f000ff00ff00fa00fa003300330033003300
  | 8, 0 => 0xffffff0fffffff0fffffff00ff000000fafafafafafaaaaaa0a0a0a0a0a0000000000000fcf0fcf0ffffffffaaaa0a0affffffff0a0a0000f0f0a080f0f0a080
  | 8, 1 => 0xaaaaaaa8aaaaaaa80000fff00000fff00f0f0f0a0f0f0f0aaaccaaccaaccaaccffffffffa000a000ffccffccff00ff00cf0fcf0f0f0f0f0ff0f0f0f0f0f0f0ff
  | 8, 2 => 0xf0f00000000fffffccc00000000ffff0000fa000000f1f0f1f0f1f0f1f00f050f050f050f05fdfdfdfd000000000c0c0c0c0c0c0c0cffffffccffffffcc
  | 8, 3 => 0xff02ff02ff02ff028f8f8f8f8f8f8f8fff50ff50ff00ff00f0a0f0a0f0a0f0a0eaeaaaaaaaaaaaaaff00ff00ff00ffccffffffffddddddddffffeeeecccccccc
  | 8, 4 => 0x88888888ccccccccf0f0f0f0f0f5f0f533333333ffffffffffc0ff00ff00ff000f0f00000f0f0000ffffff88ffffff8800f000f000f000f003030f0f03030f0f
  | 8, 5 => 0xfafaaaaaaaaaaaaaffc0ffc0ffc00000ffffffffcccc888800000f0f00000f0f0000ffcc0000ffccffffffff00000055a0e0a0e0a0e0a0e08080808080808080
  | 8, 6 => 0x3070307030703070000ffff0000aaaafffc0000fff00000a080a080a080a080f5f5f0f0f5f5f0f0aaa0aaa0aaa0aaa0fefeaaaa00000000dcdcdcdcdcdcdcdc
  | 8, 7 => 0xaaaaaaaaffffffff88888888aaaaaaaa000000007777ffffcf8fcf8fcf8fcf8ffbfbfbfbfbfbfbfbffc0ffc0ff00ff00aaaaaaaaa888a888fffcccccfffccccc
  | 8, 8 => 0xffeeffaa0000000000ff00ff55ff55ffff00fc00fc00fc003333222222222222ff33ff33ff33ff33f0f0f0f0f0f0fff0f050f000f050f000ffff0101ffff0101
  | 8, 9 => 0xaf00af00af00af00eee00000eee00000ffff0000bbbb0000f0c0f0c0f0c0c0c0fff0faf0fff0faf0f8f8f8f800000000ccfcccfcccfcccfcff00ffccffccffcc
  | 8, 10 => 0xffffffffcc00cc00f0c0f000f000f000ff00ee00ff00ee00030f030f030f030feeeeeeeeee00ee00f0f0f0f0f0f030301111111133333333ffccf0c000000000
  | 8, 11 => 0xfac8fac8fac8fac8cc00cc00cc000000c0c00000c0c00000fffff000ffff0000fff0ffff00000000ffffffffaa88aa88ffffaaa0ffff0000ff00af00ff00af00
  | 8, 12 => 0xffff0000ffff00ffff00ff00ee00aa00f700f700f700f70000ff00ff00aa0000eeeeee00eeeeee0033330000ffffffffff002200ff002200ff00f500ff00f500
  | 8, 13 => 0xffffccccffff0000f0f0f0f0f5f5f5f5cc00cc00ccccccccffff0000ffcc00000a0f0a0f0a0f0a0ff1f1f1f1f1f1f1f1ecec0000ecec0000ffff5555ffff5555
  | 8, 14 => 0xf0f0a0a0a0a0a0affffaaaaffff00aaffff0000cccc0000f4f4f4f4f4f4f4f4eeeeee0000000000aaa0aaa0000000000000ffff0000eeeeffff000fffff000f
  | 8, 15 => 0xffff0000fffc0000afafafafafafafaf00ee00ee00ee00ee0f0f0f0f0f0f0a0afffff0f0ff00f000ffff0000222200000f0f0f000f0f0f00ffffffff00008888
  | 9, 0 => 0xffcc000000000000ff88ff00ff00ff00f0f0f0fff0f0f0fffdf0fdf0fdf0fdf0aabaaabaaabaaaba0f0f0f0f0f0f0f00fffff0f0ffffffffcccccc0000000000
  | 9, 1 => 0xff08ff08ff08ff080000aaaa0000aaaa000c000c000c000c070707070f0f0f0f55555555555544440a0affff0a0afffff0f0e0e0e0e0e0e0aa000000aa000000
  | 9, 2 => 0xcccdcccdcccdcccd0333ffff0333ffff5557555755575557f0c0f0c0f0c0f000ffffcccceeeecccc5554555455545554f5550000f5550000ff00ff00ffccffcc
  | 9, 3 => 0xfffffffffafafafa8888888800000000ffffffffc0c0c0c000000000f0f0f0f0cccccfcfcccccfcff0f0f0f0fafafafac0c0ccccc0c0ccccffa0ff00ffa0ff00
  | 9, 4 => 0xaaaaaaaafefefefefefefefefffffff0fffffff0a0a00000a0a00000ff330000ff330000ff000000cc000000fffffaf0fffffaf0ffff0f0f00000000
  | 9, 5 => 0xffff0000f0f0ffffffffffaaffaaafafffffafafffffffaaffaaff00ff00ffffc0c0ffffc0c000aa00aa00000000fafafa00fafafa00fcfcfc00fcfcfc00
  | 9, 6 => 0xf0f000f0f0f000f0faaafaaa00000000ffffffffafafafafcccc0000c0c00000ffcfffcfffcfffcffafafafaf0f0f0f0faf0faf0faf0faf0aaaafafaaaaafafa
  | 9, 7 => 0x55ff000055ff000000000000ffffccccccff0000ccff00003322332233223322fffffffff8f8f8f8ff0fff0f0f0f0f0faaaaaaaaaaaaffffffeeffeeffccffcc
  | 9, 8 => 0xa0a00000a0a0ff0f0f0fff0f0f0fff00ff003300330000ff00f000ff00f0ffff0f0f0f0f0f0ffffff0c0fffff0c0ffffffff55005500aaaaa0a0a0a0a0a0
  | 9, 9 => 0xffff000055550000c0c0000000000000eaea0000eaea0000aaaaa0a0aaaaa0a00a0a0a0aaaaaaaaacfcf0f0fcfcf0f0f8800880088008800ffaaaaaa00000000
  | 9, 10 => 0x4040404040404040c0c0c0c0ccccccccf0f0f0f0fffff0f0fffffffffcfcfcfcffff00000f0f0000ffeeffeeffeeffee0f0f0f0f0c0c0c0cff44ff44ff44ff44
  | 9, 11 => 0xfafafafafaaafaaafffffffffcccfccc000000000c0c0c0cff00ff00ff0fff0fffffe0e0ffffe0e0ffff8080ffff8080fffffafafffffafac0c0c0c000000000
  | 9, 12 => 0xaaaa0000ffff0000ffffffffffc0ffc0ffffccccffffffffffff00ccffff00ccfffffffffcfc0000fffffcfcfffffcfc1515151515151515ffa0ffa0ffa0ffa0
  | 9, 13 => 0xfff0fff0ffc0ffc0ffffff00ffffcc00ffaa000000000000fcfcfcccfcfcfccc0000cccc000000005555505055555050fcfcccccf0f00000fc000000fc000000
  | 9, 14 => 0xa2a2a2a2a2a2a2a2fafafafafafaf0f0a0a0a0a080808080c0c0c0c0ffffffffcc00cc00c000c0000000330000003300f0f0fffff0f0f0f0fffcfffcff00ff00
  | 9, 15 => 0xff00ff000000ff00ffffffffffcc0000ffffffff00ffffffc0c0c0c0f0f0f0f0bbbbbbbbffffffffff05ff05ff05ff050000000000005555ffffcccccccccccc
  | 10, 0 => 0xccccccccffccffcc0000333333333333ffff0000ffffaaaaffff3030ffff3030555555555f5f5f5fffaaffaafffffffffcccccccfccccccceeeeeeeeeeaaeeaa
  | 10, 1 => 0x2020202020202020ffccffccffc0ffc00088008800880088ececccccececccccaa00aa00aa000000f333f333f333f333fafaf0f0fafaf0f0f0c0f0c000000000
  | 10, 2 => 0xffff0505ffff0505550055000000000003030303000000000000000033333333ffffccccffffc0c00000000033330000ccc0c0c0ccc0c0c0aa80aa80aa80aa80
  | 10, 3 => 0xaaa00000aaa000000f0f3f3f0f0f3f3f333333333030303000cc000000cc0000ffff4444ffff4444afaf0f0fafaf0f0fff55ff55ffffffff0055005555555555
  | 10, 4 => 0xccccc0c0ccccc0c0a8a8a0a0a8a8a0a02222000022220000ffaacc88ffaacc88f030f030f030f0300000ffff3333ffff00ffffff00000000f0f0f0f0c000c000
  | 10, 5 => 0xffeeaaaaffeeaaaa3333222233332222a0a0a0a0f0f0f0f0fafafafaf8f8f8f800000000ff000000a0a0ffffa0a0ffffeeeeaaaacccc0000a0a0a0a0aaaaaaaa
  | 10, 6 => 0xff00000000000000000000000000ffcecececececececeffffffffeeeecccc22aa22aa22aa22aaffff00ff00ff00ff00000000aaaa0000ccccffffffffffff
  | 10, 7 => 0xcf0fcf0fcf0fcf0f0000000000f000f08880888088808880eeeeeeeefffffffffff0fff0aaa0aaa0ff00ffff00000000fafaf0f0aaaa0000fffffffffcfccccc
  | 10, 8 => 0x55005500ff00ff003333ffff00000000eeeeccccccccccccffa0ffa000000000ffffffffff55ff55eeaaeeaacc00cc00cccc00cccccc00ccffffffffff00f000
  | 10, 9 => 0xf0f00000f0f0f0f0ffff0000fffff0f0fffefffefffefffe3300330000000000fffffcfcfcfcfcfcffffeeeeeeeeeeee5f5f5f5ffffffffffffff0f0ffffa0a0
  | 10, 10 => 0xffffaaffffffaaffaa00aa0000000000ffffccffffffccff050f050f050f050ff0a0a0a0f0a0a0a0ccccfcfcccccfcfcffffc0c0c0c0c0c00000f0000000f000
  | 10, 11 => 0xaaa0aa00aaa0aa00f7f7f7f7f7f7f7f7fffffffff000000000000000222222227f7f7f7f7f7f7f7faaaaa000aaaaa000ffffff33ffffff3300000fff00000fff
  | 10, 12 => 0xbb33bb33bb33bb33fefefefef0f0f0f0000000000000aaaaffff2222ffff222288880000000000000000000005050505ffeeffaaffeeffaaffffcc0000000000
  | 10, 13 => 0xffffffff5050505000a000a000a000a0ffffccccffff8888ffffffc0ffffffc0fffcfffcffccffcc0022002200220022ccccccccccc0ccc0000f000f00000000
  | 10, 14 => 0xfff0fff00000000ffccffccffccff00aaaaffaaaaaaffaaddddddddffffffffcccccccccccccc00aaaabbbbaaaabbbbc0c0f0f0c0c0f0f0ffffffffffffa0a0
  | 10, 15 => 0xff30ff30ff30ff300c000c000c000c00ffaaffaaeeaaeeaaffff00ffffff0000333333333333fffff0f0f0f0f0f0f000ff00ffffffffffff00005f5f00005f5f
  | 11, 0 => 0x1100110011001100f3f3fffff3f3ffff000a000a000a000a00000000555500000f0000000f000000f0fcf0fcf0fcf0fc0000aaaaaaaaaaaa5fff5fff5fff5fff
  | 11, 1 => 0xffffffff0000ff00fefcfefcfefcfefcff5fff5fff5fff5f0f0f0c0c0f0f0c0cf5f5f5f55555555588000000880000000a0a0a0a00000000ffffffffffff00ff
  | 11, 2 => 0xaa0aaa0aaa0aaa0afffffff0ffffff00ffddffddffddffdd00ffffffffffffff000000003f3f3f3fc080c080c080c080ffffffeeffffffee3fff3fff3fff3fff
  | 11, 3 => 0xf000000000000000b0b0b0b0b0b0b0b0fff0fff0fff0ff00fffafff0fffafff0dddd0000dddd0000fafafafafafa0000000000ff0000ffffaa00a000aa00a000
  | 11, 4 => 0xdd00dd00dd00dd00ddddccccddddccccc000c00000000000fffffffffffafffaffffffff5555ffff8888cccc8888ccccdd55dd55dd55dd55ffffddddffffdddd
  | 11, 5 => 0xffe0ffe0ffe0ffe0cccceeeecccceeee8888888888008800aaaaaaaa222222223333000000000000ffffffffffff3333e0a0e0a0e0a0e0a0fcfcf0f0f0f0f0f0
  | 11, 6 => 0xa0ffa0ffa0ffa0ff555555555555000022222222aaaaaaaabbbb0000bbbb0000fafffafffafffaffffffffffbbbbbbbbaafaaafaaafaaafaffffffffffffffaa
  | 11, 7 => 0xeeffeeffeeffeeff00110011001100110000000000003333ffffffffc000c000ffffaaaaffffffffc888c888c888c888fcccf000fcccf000fffffffffffff000
  | 11, 8 => 0x88aa88aa88aa88aaeeeeeeeeeeeeccccffeeeeeeffeeeeeeff22ff22ff22ff22cccc0000ccccccccbbaabbaabbaabbaaccccccccccccfffffcfccccccccccccc
  | 11, 9 => 0xaaa0aaa0aaa0aaaeeeceeeceeeceeecfffffffffffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3a0700380440360680080040160340c810401603400018402e05800804401600c0a800402802003804401600c09800402402008810401603407800401c02003804401a0040000c401602800800401202003804400c014008044006008008004
  | 4, 0, 1 => 0x620c000804405e02800804403a0200202e405a0200382940580ac0082a402402003829405009c00804404c09400804402402003824404608800821401600c07820402401c0201f401603c0001e4016034008004
  | 5, 0, 0 => 0x612c25001008a1240e80800201142401201011c2328030561140084450360200082103ca02c018430840114058120820a820280b01a0040203f507c07404001008a00c1e83c00201140183b07400402280307200402038506e0480e001008a00c1b00801e0854058350020101a280b0660c8008045
  | 5, 0, 1 => 0xc214828804030a1800400100817d40181b0020102f280b0ba0200205c50b614804001008a1680e80800e0114278140020102ca8030240702384450060202c0100aea02c0901c0ac01140585501000410a8520020102a00c50a614828801008a0480e00100814142781d01000402284e09a130008045
  | 5, 0, 2 => 0xe607404001008a02c090080021c94388520a20042328700360f000804501600c3786e020a0f0008040da03143601401011c0228080b01ac0801e50d404834801008a1800901c0020854340120100040228670240d40082150160b033001008a00c328640080614090080b018c0828030c40f0008445
  | 5, 0, 3 => 0xce0481a847008a21c4303500201140580d10a00442284802402023804501604841882102a1800e8050020114058081001fc08280b0fc0d40080450fa04804001008a1ec018120101f143d8030d61b808280b0060540207a50e0130008040f2a1800907800806142a8080020103ba8030ec0203a8745
  | 5, 0, 4 => 0x1614833056008a254158450020114278120100044a280b00624c00804501624800804122a00c1584512004142908f06a00402284f0240202b02950c00480e047008a00c2608e00201143001d11a00402288c0100040208b50060483704708ca2281582700201140580302400444a80b0242202b0815
  | 5, 0, 5 => 0x16088008040f4a05034801008031405855024004152803010004020a4514604841856008a00c5103c00806140181201028450289f0980d40080450160484f056008a00c4e80813826d4068360780040228030c426800844500608c4c801008a2601580800211144b81212c004022817024130008045
  | 5, 0, 6 => 0x62cc0409c042a00c0d8a70840114018b21620040228b00a42bc008045024070238ae008a02c0183c15a01140581201015856280309a1300080450240702b0ab008a2600904c0020114018aa01000402288c03a02002018500627404047136a2a4090080082a140580d14e298022812002010488a55
  | 5, 0, 7 => 0x242185e801008a00c0900500e1194090bc08e1180f284f10e1a400804501603402084030a048040bb0080314058520101585d28b90560200080450c002000844116a02c5c0b700201140400116c01045a80300429c00804500606c04001000a02c5a80100824540100d0780040228030562d0008045
  | 5, 0, 8 => 0x1880ac1a801008a02c018081860614018650c800402280b0281440080450c007404044030a1842905100201140182b00211061281d0102d802018504608819001008a02c0900403030545188701015840a80b1800d40080450100040208b17ea02c0189900211143501206a00422280b0060485f0a15
  | 5, 0, 9 => 0x634868801008a1c4070350020114300120f000402281d0100100c0bf50e004800844070a00c680450020114018cf0780100c283e07213000804500633826001008a3342684c00201140580319800410a85a1963280080450060482c0c9190a02c6383500201146305207800402286018a020008045
  | 5, 0, 10 => 0x1b40486e801008a02c4388300237146d82b06a00402280b1240d42b00451b412c04004030a00c090080b028546d0120102704da8601b20700080450620480e001008a02c068d80020114058030240546ba8d6024020570d550240206a080020a02c0186602a01146980d07800402280314429c208045
  | 5, 0, 11 => 0x3a3a004001008a02c738e50020114730081ca00402286003a39000804500606c1e004030a02c718510020114018a207800402280b010004390df51c407404004030a02c018320823854300121c00042228121c00045b00451b4070008041bea02c0186608437943d89206a0040228da0240202389b5
  | 5, 0, 12 => 0x1d60ac77801008a02c068190020114058031dc05402284d1da1300080450243800080417ea3b02905100201140683c0b000402280d14e0040200c518c14828801008a00c1b06608408547582b1d400402280b01a004020e9511807404001008a2a40900808e0114058220cc00402280b14e028008045
  | 5, 0, 13 => 0x130130008041bea00c090f90dc0414298f80100040228da1ee0200080451ec048040041eaa3d0290080021114058031e63c80228600640700080450900480e001008a02c068010082114278120023702ca80b1e20f00080451d60a004001008a06c0683c00211143383206a00402280b0063c0040a15
  | 5, 0, 14 => 0x164041e001008a00c800081381d147582b0dc0040228601fe0f00080450160507f001008a02c068fd0020114058031f80040228031f63b80080450c0364008040b2a12c040010081414090fa0c600402280b124004020c151d60ac008440b2a02c0180800230d4300140d200402282b0f00040201e5
  | 5, 0, 15 => 0x606c008210b2a3682580800201148584d09800402280b02420c4001050c042804001008a02c068a701e01140580d0080603d28032120202c01052100ac04001008a02c019070101f140181217811c83280b20a0d482004500640c1e001008a00c0d8320020a940e8080020105fa80b0244082b0045
  | 5, 1, 0 => 0x606c1e001000a4580910f00201147101d0100040228600240040211550160481a914020a44c0904c00201140585201044808291102402023804501607404004220a02c0186600817140589221e00402280b21c1980080450240d40080421aa00c1590c08e01140581203815814a8710240202b0295
  | 5, 1, 1 => 0x19e0481a804030a4840901c00201149004c0020100f281d0100040211f50060ac2280123ca02c0191d23804140191b07800402280b0240202b11a509e0480e004030a02c160a70020114019190980048c284f22e0200080450c007404090020a1200900100816540580314e04c0228030360f0008045
  | 5, 1, 2 => 0x25c0200080403ca13c0a0080021114278d901000402292d0240202384650c23e004001008a048040040304b14058032561040828730240700201850c04a8040011aaa02c0192925001140585201049c93280b24a1449200450c00487f001008a48c0904c0020114910520100040228cf0243b4008045
  | 5, 1, 3 => 0x1603433004030a0ac9c00800201143013701000402280b002010608df50c00489b001008a00c268230020114058ca0020109aa9340980040201e500602099804018a00c9904c0020114058032620040228030564c00084450160482b0290b2a02c0192f25001140580823a15840a848024374008045
  | 5, 1, 4 => 0x613426143008a02c4f83500211143001d01050802280b0a41442201850d804804004150a50429008008061409035002010a028701241300080450c004832001008a02c090800dc4fd49f02b01000402280b01a4f40080450060480e13c020a00c0d93b00201143013a0100040228122720d4020185
  | 5, 1, 5 => 0x65341e001008a0740400100853145181201052c08280b12452800804501600c370100aea0482600100852543001d002010a4280b00651c0080050065181e001008a180a283000201140580314e05402280b01a0f00a80450e0130020181bea02c438830ac20546781206a0040228eb288058008045
  | 5, 1, 6 => 0x362481a801008a02c090080f807940586b0dc0400f280b0a40100c05450165501a801008a54c290080020114058120025480f28602a202000804501600c190c9088a148040010085414a78cb0380040228120100040212c51300ac22801008a00c0d94e00208543012a0100100c2848024014008045
  | 5, 1, 7 => 0x9e04804001158a02c0695c00201140915b06a00402280301011c0208b50ce048ad001008a048041592b001142781213c00402280b02455c0084450060485e0012aca254090010080e14278520cc00402280b04429c0080450060f0008040eea02c0908310244143015501000402284f024158408595
  | 5, 1, 8 => 0x1605034804030a02c019620820854b082304410802280b1240d40082a503a02031801008a580af80800201140181209811c15286c0240202380451b42740e001008a048430350ac0114a085201000402280b0065787900450b4048038040b2a33c1a8010081d140180201000410a95d1d0020008045
  | 5, 1, 9 => 0x160f0008040daa3640400116c01142e8a20100040228031440040208452d4364b4801008a02c0183c2d00114278120d215802280b01a59c0080450c04a804001008a1b0090080025994059650780040228600960040205950c00744b001008a02c5a96400201143804c0020106fa8032c60f0008045
  | 5, 1, 10 => 0x2c05c804001008a19c0903500211142401201000422293906a004020df500604800971018a180b081c0840114058352e0004022812010010b781e50060480416e2aca364040010082fd4300120d20100c28031c81603581050e013400804070a180b680808401140400100837c96296c0105ac008045
  | 5, 1, 11 => 0x240204e056052a02c2a97900201140591706a00402280b0060c8bc01050c004804007052a5dc2900800201142d0120105d808286c01011c020df50b404802807008a2300e80800e01140580d14e0100c280b10e0702b00450060acba801008a368090080025d14058140d200402280b064004021735
  | 5, 1, 12 => 0x240203184708ca1c00904c28601140582c01000410a80b0060c83701052fa04804007008a28c290510020114968120102704da8610100100c13550240202c056102a02c2917c00806140597b0a20040228020780040201e500002c0680100081742684c0020114bd04d0982b8022897024020020185
  | 5, 1, 13 => 0xd804804047052a048c304c08e01140582c02400415280b0063cc00804530a04804007008a6100903500201140900808e010c1a860024608c080450160204006b020a0487d00130001140580328a0041028732fe0200080450c05f80e001008a00c1783c00201140d8a70340040228520a2004021505
  | 5, 1, 14 => 0x66341e18c008a02c090080883d542d01201001c22280b0060200a821501600cc5801088a00cc500808411940180831247408280b0066202087450b40b402801008a070008041be2fd40d83c0021100f28360ba58800804501600c7900430ea1800e00108837d40e00116c0106fa897024020008045
  | 5, 1, 15 => 0x1600c07804000a02c0683c0ac01144b8080020106fa80b00602099804501664c04001158a02c019921e401140181201011cb3280b01a6440080452f406c1e0ae008a02c0186b0dc4fd4090080025980f280b0060040219050d445c04001008a0d8040420420794058a701e0100f280309a63c0098e5
  | 5, 2, 0 => 0xc00480419a020a00c090082ac0614278121060046e280002402003829403a02000980008a02c1e015008079409008002598cca8600100100c08b50060487c8c9190a120090bc002011405803002010cc281232e13000804532c04804001008a02c438080ac20543001d010004caa9940620f0008045
  | 5, 2, 1 => 0x101604006b020a02c018320820854059a107800402281b01a0f002018511804802801052a680018120101f140900808e0a40f299f0360f00080450066781e001008a00cce8080020114ce05201011c02280b02402003829501600cbf001000a0480406313826d4058030641041528eb0020102c99b5
  | 5, 2, 2 => 0x240205b029020a694090080020a540900800e11840a80b0cc0040206d50360341e001008a180d201c00201140580d00221008281201016040010509e04804007102a02c0197e25001140901d01001c02280b0060c8151a350c007404004030a02c0183c34404140580313200402280b006264008005
  | 5, 2, 3 => 0x1600cb1021030a02c018f302a01140183c3560040228da03a07000804501600c00804354a02c019a900201140904c06a01c02280b03a0702b00450066a026004030a02c0900814207943001201015814a8032120204e09b50c00740080403ea0480409c15c355405803078010d3a80b006104151a65
  | 5, 2, 4 => 0x46088008040e8a02c0183c02a11140d80d00201042280b0240202b0245024020008ac018a02c018080881714058120102003e281201011cc00295016048ab801008a02c018a701e1114058030643240228120460880201850c036c1e001008a02c0180435e6b940581235a2b86429ac01a0f0008045
  | 5, 2, 5 => 0x1180740e001008a074040010886d54058120100107aa85a024020038045024020008b61aaa6d00900800201143001236600422280b0065140780050c0070008041bea1800900836435540d80d0020103d28020660f000804501600c0780407ea02c090080ac0a5405803362004d82961046088008045
  | 5, 2, 6 => 0x66e81e001008a02c090080524414dc85209800402280b01a00402000501600c020181d2a230090080020a54058030246e00829b70240200201850240204009c136a2300900800209140580307803c70a80b0060480407c50c007475001008a048040070086d940580303203c02286018a004020595
  | 5, 2, 7 => 0x2c018120102854090080026f002289702402000844502402003804052a02c0183c02a01140580314e03c00280b006004021bb5
  | 6, 0, 0 => 0x16720290510020118059c7010004020df638c714090080020118059c4010004021c3600606c0906e00201180181b0780040207a61460480400138401183881201000423050601600c4380808e0118018120384f00080460165f82a83c0020118018361e002000821601670429008002011805812010700021bf601600c4e81c0020118df003056004021bd6
  | 6, 0, 1 => 0x60480400108873d8758120020102c80c60065840400f00803180589229c0d40080462f400c1584500201180580302402048010616000c2684c0021118e70360a402000804601600c0400100873583886c0242f0008466006048e604c00201180580306a004021cb61a600c090350020118018120107280080460e200ca283c0021198058030100100c1c96
  | 6, 0, 2 => 0x60481584500806182d060010004021da60240700089c0080798460da024020008466016048040010087658058030247606401863ae1b0090080020118058123ac020008046016754090010081658058030243200c1d4601674c090080020118058120880602c81e6006748040010e80318040800020106f80c601600c09008002745805803024020e80046
  | 6, 0, 3 => 0x1600c490081200418018830020106f80c6006288290080020118058033cc0042104463ca00c0400100837d801812078004021e4624400c090080020118058950240200080460060480400108878d805803024788008046006048040900207858019e01340200084463be00cef0010081658058033ba1980087460167700900800806180580302476c008046
  | 6, 0, 4 => 0x16710090080087c18518030240200201863de0d8090080020118019ee010004021ed6016048768e40020118058120107b02b00463d61800900800201183d8030240202b004638a1800900800201180181b0240100c1ea60167a4190080022058058033d002000804600000c1584500211147582b010004020816016148288010081198058033ce020008046
  | 6, 0, 5 => 0x167e40900800201180181211e02000844601600c090080027e18058030247dc37010601600caf0013ec011801812002010fa80c6006048c90010080318058123e80d40080460d400c0400100837d8058030247cc00804601600c190080820a980181b3e402000804601600c091f10020118518da0242f000804600013c0e808002011405803024020939266
  | 6, 0, 6 => 0x2c0901c0ac0114058320100042201e601600c090010088098058030248050000463fe0200080403c0318ff0120105ac008046006048159fd00201180d80d0240200201860163ac0916200201180580310e7f0008046016048370040300798fd80309a130008046016738290510020118059e9024070008816016048041fa002011805803238004020df6
  | 6, 0, 7 => 0x166840900800201180182b08a0044e004601600cbf14e0821118058030100040220b641400c090080020118058032fc020008046016021020044120798018870100042200c60060480400100882190380340c0200080460160480409027e81580181210c0d40080460161b00914e08201180181b01081000804601600c7800100816580581201080c008046
  | 6, 0, 8 => 0x1d61d809008002011805803064004020386016850290510020118058034261980080460168490880800201190800309a0204e004601600c7806e0020418091620020100f00c601683c0900100883982d06002402000844601600cb100100808580181241a3200c00c60160483480100860d8058034180200080460b40480400116c011805803024020998046
  | 6, 0, 9 => 0x161c0268080080618058034347980080460165141e0010081b580580309a1300201860d813c0a00800201190c860024020020186006248040010088218be860010004020df601600c0921800285d80580301000402216601600d0a8080020118058120380042201e637c710158080020118df0030561140201860161c0090bc002011801812278004230596
  | 6, 0, 10 => 0xe01800904c0020118059611da0202100460167a4090080028858058030245e00082a60f600c09008002881801823010004020df60060490f84c00201190f1c40240200080460160480421d0020118380120100100c00c6016870090080080618058033ba02000821601600c090040305218388da02402000846643634c2900800201183080313a020008046
  | 6, 0, 11 => 0x6584510660020118059e90240051585960d80480409c0080419150030240202b004601600d148080028a1801a270780040200c6006048b1001008899830a250240200080460168902903c0020118058031c8004640df6006048040040305418058033ba020008c360165e80922315c011805803024020d1010601600c0900800288982d00b10e0202b0046
  | 6, 0, 12 => 0x1b4048040010086398058030101080203f60160340e80800201180581201000422233601600d19008002011805a310a40200080460167a4438080ac20580580302402000a28646000c090080020118058030100040222f60060080914e0020118058030640040222e645a048040010080318ce0600240040205960067800400108837d8058034580f0020186
  | 6, 0, 13 => 0x1600d1f00800201180580313402000844601600c1584500211183d80347a02000804601600c00a3c0e81658018120100040223b601600c290ca0020118300120100040223a61ac00c090e000201182404f02402000804647200c0400147037d8058030100040205c60c00491b8080020118018120100042223660240200084603c8d580580d468020008046
  | 6, 0, 14 => 0x1600c3700100815d8058030249100080460c27a4090080022058058030cc00402209601690c0900800201183801209800420804601600d210080021d19209ce0a40200080464800480400100807983d803024390480106006020008040f20319080120102004e004601600c438830021118058032c429c0080460168fc0900800201182d012010004020bf6
  | 6, 0, 15 => 0x42000c0908313801180183602402000a4b648200c25808002011805a4a0240200080460e21b0090bc002011805a490a402000804601600c0900105468d80580349002000804600606c0906600201183897a02402057046648e00c0900800201180181201015802246648a00c0900800201183001d01000402029601613c0e80800201180000b024020008725
  | 6, 1, 0 => 0x1600d288080020858058034a002000804601604876808002111801a400240200082160e217409008002119805803024578020186016048008ae00807d85181201052c00804601600d2780800201180581210e0202b08160160492700800201188586a02402000804611800c1680800211980580349a0f000804601600c4f8080080619260120100040201e6
  | 6, 1, 1 => 0x2d419c490350020118058030100046f25664aa00c090080080618058950100f000804601600d2a0080020119298030240200084462d41800901c0020118059c4024240370106016148288010083218018eb0560200080462d40481a8010080318308120100042201e64a4048040040300798058032561b80080460165a82683500201180580302401c020596
  | 6, 1, 2 => 0x1600d2f808002011838803024978008466006974090080020118058034b80100c059601600c0900800296d805a5a2a80d400804601600d2c9620020118090080020112c01e60161740400104237d805a5713a02000804601600c0906e0020a980181201013003804601600cef00800201186d0120101300201860161c0090450020118058da01011c020df6
  | 6, 1, 3 => 0x160b0090010081658058eb03a020008046024218768010081658059c402402132804601600d3200800201180186002802000804601600c0400100898d80585214e0d40080460060ac2900808e0118058da212020008046024148288010080318058124c402000844614600c0406b0020118b509206a0040200c64c2048158080080618058034c0020020186
  | 6, 1, 4 => 0x4d45042900800201180181201011c2323560b402c0900800844180586b0dc0040201e609e00c090690020118058030249a400804601600c090040306f58e20f00100040200c60160d41e0010084d58058124d00100c01e601699c0900800211193300302402000804600002c4900100824540594f01000402135601600c158080020858058120cc0100c01e6
  | 6, 1, 5 => 0x169bc0e8080020118059e9024020409106016048768010820a993700328a0f0008046006048f300100803180580302419810818603a0200080403c031846012010004021b66016034ee8080021d180580313a0040205960060d80900808806180581227a0040201e6006218040010086999368034d80200080460169ac090350020118058da064020008046
  | 6, 1, 6 => 0x240213b8040300798059610840102c81e64ec13c0900800201183080328a0f0008046016048040014ea01186780d0240200080460c0048040010089d193680302400402059609e00d398080020119080da13a020008046016048042720020858058eb02432800804601600c0400108837d93880302402000804601600c090080029c182d0e2024020008046
  | 6, 1, 7 => 0x1600c0927f00201193f0600240200080460167a5360080022058a080302402002018601600c4c80800201180580d0780053e80460b4048040010089f1800003010004020a4501600c0927b0020118058080020113d27960d40480403500201185804c0020106f81e6006048040040309e18018120460f0008046016254040010081d182d060024020480106
  | 6, 1, 8 => 0x16048bc00119007980581201000402287601600c09286002011827812010004020dc6006218008040b237d94286002402000804601600c09051088061805a84024a0c00804601600cb0842042165805a8202402000804600606cee83c0020118018080020106fa8160b40480400100847d90d81206a0040200c61b40200080408c37d8058da024a00008046
  | 6, 1, 9 => 0x2160480400113801180580d4260200080460167a40900110216580580302402146810601604804001088a318058872c80200080460560200080403ca2d80000309a1300080450165e81900815c011805803024a280080460c0048040010084b19449dc0240200084460002600904c0020114f480305611400804601600c1e001088a218058120d20040201e6
  | 6, 1, 10 => 0xce00c09001008245805a240a4144008046016254b08080020118e705210c02000804601600c1904100806180585d064020008046522368090080020118278030241b800804601600c190080023858058030100114801860060acfe8010081d19478032fc0200080460062880914e0820118058520a20049380460060ac04001008309801812010a38008046
  | 6, 1, 11 => 0x1600d4b00100837d805803024a540080464de1cc090080087c18f48120380044e004600604826001008a519498120100040200c60161b0090080ac0118059451da0c800804601600c0400100872580580302429c20844601604804001008a498018120102400823660169cc040010080798360120100044e044601671009008008061805803002104150df6
  | 6, 1, 12 => 0x60481584500201180580353a02000804616000c0929c002011805803024760008c8601600c3796200201180585d024070008046016a6c0900800201181f012098004020c8601600c090011907518058120021102c81e60b4180bf00800201194d0120100114c81e653002c49035002011805803024020a100460240054b8040b203180184d0a4130008046
  | 6, 1, 13 => 0x1604804056008245805aa402402000804601600c0900854606195100302411c0205960163695080800201183d86c0240200080460065140d8010082118ee8080021d00f00c6006584b10230840118058032fc0f00201860ce00c092a0002011801a1a53e02000844601600c090ef08e01180580353c538208046016048290560081658059dc024020008046
  | 6, 1, 14 => 0x1604876808120041830012010004221b66016721558080021d180580308a004022aa601600c092a90020118548730240200201860164941580815c0118058030241980082a6016aa0090080020118090080022d8021b6601600c1e00102a0119538030242f00080460c23680900800201180181b024004021ea601600c092a6008061805803024a94008046
  | 6, 1, 15 => 0x3603409008002011805803024004642af64a600c090081200418018120104f04e09b601604837001008079801aae0040f000804601600c00aad0081659560120100040201e601642c0900800211187582b0100040204460e0048040010080e1805833024834008c8601600cb08082660118059ce0aa020008046006160008040b237d85188c024020008816
  | 6, 2, 0 => 0x60483c00113801180580305602000ab8601600c26a0d0023218018f0010004022b7601600d5b00800201180181256a0040200c6090048040010081198e705201016000804601600c0e94e082011805803010004020a4653400c092b4008a6582d08c010004020df601600c09001082acd9590080020113c80c601600c09008020ac5801812010ac04e0046
  | 6, 2, 1 => 0x1600c090960080618360da02402000804614600c090fa00211180182b57a1140080460060ac04001008af18058030241b800821657600c978080020118058033cc004222566006ae80904c00201180181241a0046400c60060ac5e03c0020118058124c402048010601600c43801008ae580197e1445380080460167a40901c0021118e70080020109a80c6
  | 6, 2, 2 => 0x1600c43804030165830012038004020466432180090080020118018122c408c008446016b040900815c0118058032f2004020df60160200080458007980181b0560f0008046006048a70c9008031805abf0100100c0df601600cb080f00832183387002402000804616000c1904c0020118058120020102c85060060484400100803180181257c0040200c6
  | 6, 2, 3 => 0x1600ca38010081e9805803010004022c860e004804001008031805a1c02402000804601600c9501c0020118000610a414400804501600c09001008521836012010004022c26024b1c0409c008079805ac6024b140080460160484006e0080418058030240200097165220480e00100803180587009a020008046588048042c3008b0980580309a130008046
  | 6, 2, 4 => 0x161b11e808002011805803024a0c0082a601600c090470881658f280302402000acd60240200080417e6d9805803010b300080460165f87680800201180580302420c008dc601600c09001088b2d8090861da0d400804639c19c09035002011801812010004022ca60060d8090e4002011964803024020008046016020e00041be6fd809008098004020506
  | 6, 2, 5 => 0x6b3c0900800201180181d0102700201063ae00cee8080021d183d8120100040220562a600c090080020119670120100040201e639c1800901c0020118018c60102dc008046016174090080023798a081201000402081601600c1103c0020118018120ac0102c80c6006048040010085418058030a40201081860c217409008002011805803010240080df6
  | 6, 2, 6 => 0x1600c090320820a9805803024af4208046016049068800023218058030241e000844601600c092d800232196b8030240200080465ac1800900800201180580302402000ad56016b500906e00201180581200201169859600606cb08660020118058035a4020008046006048fb8f908201196885d02402000804601600c092d000201180681229c0040200c6
  | 6, 2, 7 => 0x1600c0906e08e0118058034b2b7000804600606c0914e00211180182b17800402074601600c0920d002b6d95600302402023804601600c092da0020118360120100040224660060480409c1362058058030242f82201860160484408000201180181201027002174614600c0400403037d83001201038000804600658404042008b6587581b024020008046
  | 6, 2, 8 => 0x1600c0915e0020118058920100d40084460160c80400100810180196106c0202100460001800907800201147600328a0f000804601600c09001008b8180580313e0200080460167100406b0020118278870100d400804601600c091620ac011805803010b7c022de60e200c0e8bc00201180181b010004020216016048768080028a18058125ba020008046
  | 6, 2, 9 => 0x6048040011aa03182d00b1240d40080460f600c0916200201180585d0a419800804606c1740900800208582d060010004220df64a4048040010080798058035c40200080460b4020008b600837d8058600240d40082a61d60ac040010088cd8058da024004020596006020008041be82180188606a004020df601600c1920d1920118058035c2020210046
  | 6, 2, 10 => 0x16184290510020118058035cc0f00080464c2048158080020118058034b80040205960160480413c0c604180580329cb942080460e23680400108c37d8300120a41e000804642000c090085c80118058121200402c81e6006584158bc00201182a8120100040200c61b40480404c00201192a803024020008046006048008045c60318058120102b80228c6
  | 6, 2, 11 => 0x1600c040010e8bb98018120dc0042200c63d207404001008031851812010004022ed60c28940400100837d801808002010e180c601604934001008079805803024bb00084465d604804001008ba980182b5d20200080460160cd0683c00201180181201000574004601600c0900800869d97380305611400804600604804001088b6595d8030240200082a6
  | 6, 2, 12 => 0x5f25a8090350020118058125f0020008046016bdc090bc00201180580302419800821601600d0994e08201180181b14e02000804601600c0400145037d8018120100117b018601600c040015ea0118058035e802000804601600c0406b5e60618018125e4004022f1601600c092f000201180d80d0100f000804600604826001008bbd801812046004020d76
  | 6, 2, 13 => 0x37c00c158080ea011805803024c1000844601600c040016060858058036040040208460b4020008041be2fd80585d02402000b0160160480d04c002011830012038004020c8601604980008002011805803024bfc2b004601600c09001008bf98058520a22400080460060482c2fd0020118058035f8198008046006bec09008002011805803002010c3afa6
  | 6, 2, 14 => 0x16138090bc00201182d060024020a1004601600d83008002011923803010004020df60240213b8010080798000031440f0008045016514068a700201180182b08a00402074601600d2200100837d80597e0020102c81e601600c0900860a0418018120100042382960161740900100816580580356419800804601600c090011c216580580d0240200082a6
  | 6, 2, 15 => 0x1600c0905100211183030d02402000804601600c0930c0020a9801b0b0240200080460167a4090690020118058ed010004220df601600c1883c002011805a4e010004020df601600c0407f0020118c2b0a02402000804600000c0d83c00806140581206a0045702a60060480400120c8d5805832010004023096016049068016100799838120100040201e6
  | 6, 3, 0 => 0xf6c4c0900800201180581217811c0201e601600cb0808624011805803024bc800804601600c04001622c4183d80353c0200080460060480405808806180580361e0200080460002300e8080020114058031e03900201860162481a801208011805b0e0240200080460160484006e00211180180202402000844601600ca28010086998058950240f0008046
  | 6, 3, 1 => 0x60218c00100803180580302411402018601600c0906608e01187582b0100040205961460487d00115c011805803024c5c008446016c5804001008079805803024c5402018601600c09008002c518300120100040208b601600c190010820118058030100052d8df601600c04001008a418058030240140380460e21200900800211980d80d010004020746
  | 6, 3, 2 => 0x60ac5e00100837d805803134004021d463880480400100878580580305a004020596016c78090080ac2058018120100040231d601671009008020c71805803024390a1804602402000804636031805803024020bb010601600c0931a0820118019620640040200c60160340914e01e01180181d0100044e0446016048040016320798059c4024020008046
  | 6, 3, 3 => 0x1600c09008002a8d80585241a1440080460f600c0e8080020118388030243bc0084660561480416900201180580364802000804601600c950010081658058eb0240200082a600604991801008031805b2202402000804601600cbf03c00201180580301c0200201860167104900800201180580302402190810664000c090080020118058080020118f81e6
  | 6, 3, 4 => 0x1600c00b03658c4182780d02402000804601600c090430020119958600240700080460240200082a03c0318058036540200087465587a409008002011833a240240d400804601600d94808002011801812010004023286016bdc0904500201180182b0102703a0106016049938bc00201180580364c021928046036034b080800201180000b01a004020845
  | 6, 3, 5 => 0x118120090080020118058030100040232f601600c0d83c0080618059de0020102c81e60160480413c02007982d0120100040214c6016950008040b207999700302402000804665a1740900800201180580325e5382080460167a4c98080022058058034b202000b0360e00481584c0020118058031781ac0080464208b40900813801183001d0100040201e6
  | 6, 3, 6 => 0x160480080441c07984c02b0100f00080460c00480e8080080618059e901000440b3560060ad9a008002011801812056004020c2601600c09096002011999860024020008046016020008041bea1d999003024834008c860161c0090086620118518121da02000804601600d0d00800806180181b07800453004657604804001008079801b30024130008046
  | 6, 3, 7 => 0x1600d9d00800201199907002402000804666400c0904c00201180181d010004022c2601600c040010e8ce58018121201b80800c601600d1f03c0020118058030780059c0046016048040560080a58059930100042201e601600c09066002ae184606002407000804601600d570010082118058030240219b82a6016cd8438010081658059e90022042c8df6
  | 6, 3, 8 => 0x1600c1e001008cf580580328e19800804609e048040011020418058033ba0202b0746016048040560089e58058031e002022018600629c040420080318058125400042233c60b41804f8080020118059c40100100c0df60060480405819004180000b006020008c350167a4090080ac3718058120100100c33b60060480405800804180900815c0106e00c6
  | 6, 3, 9 => 0x6048043431380118059dc010004020df60060ac2280100837d805803024005a1341601600c093041200418058033ba020008de6016d00290010081658059c40243902b004601600c008c83a837d8058010881646f81e601600c0400102015d8059e902402000b3f601600cbf33e00201190816a0240d44e00460b4230090080020a5805803010508020df6
  | 6, 3, 10 => 0x1600cb0808042b798058030104ac00810614600c0400100837d8df003056004020c2609e04804001008d1d8388480240200080460060ada300800201183d9c402439000804601600c0900828611183001d0100044e00460066b00906600201183d8033ba02000874601600c09008002d1580581201000414b4460160480414b020079805803010064210046
  | 6, 3, 11 => 0x1600c0480800201180001d010004020bf501671009008008bb58388030241b8008466016048480800dc041805803010811a4804601600c6900800201180586c0245880080461c400c09008008a658388670240d40080460165e8090082960418058030cc0040234861b40482614a0020118e30030560200084460e200c4e8080020a58058030240045f0446
  | 6, 3, 12 => 0x1600c04001008d49801a0d0023206f80c6016d4409035008061805803024d4000804669e04804001008d398059e9024021a6b4c6006049a580100803182d0120105d800804669400c090fa002011801aa10100042323561b4048040010080a58388600240700080460060480409c1361118018362fc02000804601600c2286b00201180d80d010004020df6
  | 6, 3, 13 => 0x1600c0080429037d8058036b402000804601600cb1042008d6580580302400402358601600dab83000201193b08c02402000804601600c093560021118058030245382082a60060d8ee8080020859aa8030241300080460160cc090080080618019450360040207a601602035801020079805b020580f00080466a800c0900800201182d353024020008046
  | 6, 3, 14 => 0x6c000c0900813826d80580d02402023804601626009008008061805803024d7c008c860003682580800201140586003a02000844601600c191780020118300120380045b00460065b0040580020118df003010d780080460160740400116c011805a1c010004020df601600c090bc002011801812010d744e044601600dae35b00201188884f024020008046
  | 6, 3, 15 => 0x3a0200089c15c011801812010004023656006048041890080619b20030241b80080461a6048040b700201180580e0980d400804601600c008040b2d8d86d0121780040200c601600c4c83c0020118058031242f000804601600c093620020118058eb024020008216006020008041be5418058120440c8008046006d840904c0020118058032fc144008046
  | 6, 4, 0 => 0x1600c1900108816583002b0102dc0080460e200c4e80800226d8388a90240200201860060480413c08c041805803056020008de60c00482636700201186d012056020008446036048008041900798018920100100c00c601600c040011e4085805803024d980080460e200c09069002011801812010004022f660060480e0010088d58058030101ac00af36
  | 6, 4, 1 => 0x16dbc0900800211180580319e0f000804601600c1900100868d9b70030740200080460165e8090086da0118058034080102ca09601600db603200201183d8030240216180460060486600100803180580341a0056d8df601600c0436b0088258df0030565f00080460ce00db50080020118059c40240202b044601604800804658079805b69024021b40046
  | 6, 4, 2 => 0x1600cbf14e0020a99bb85d02402000804601600caf00100837d805803024021bb2f366ea00c090080020118058032121b8008046016074040010082fd8000030360f000804501600ca2b74002011805855024004020c86006da804001008031801812098dcc0080460a614804001008dc98058121240d40084466e200c1580800201180184d098004023706
  | 6, 4, 3 => 0x1600c1906e0020118058eb024020238046006048040580021118058030de0200082a601600c780e40023218360480240200080460062540904c0020118058031e039000804601600c0937c0020118068120100042200c6016368008040b237d8058036f60f0078046016048040800080618058036f4021bc804601600c090086f00118058120102409f81e6
  | 6, 4, 4 => 0x6048008460b28d580900808e0100f00c601600dc000800201193b06002402000844601600c090450020118018360560200082160161b00e8080020119bf8120100040237e60c00480e0900020118388121780042301e60163680900500201182d01201018c00804600606c2903c00201186d008098004020df6024070008ae16c011805803024df4008046
  | 6, 4, 5 => 0x1600c090900202f9805b8409a020008046706184290080020118278120100040234e601600c0080437a37d83d8120100100c01e601600dbd866084011805a680020106f81e6016e080900800201183381206a004020916006180090080023558058660020106f81e642000c0920d1383218058033ba7980084460f600c090083ee041805b81024020008046
  | 6, 4, 6 => 0x16e2809008002e258be8d60240205700461e8048290080020118d600d02402000804601600dc40080020118058030100040238760161b00a0010081658058ed06400420804601600c3300104237d805803010b7c21044601600c09008002e1980580370a0200201860060d80400108837d8388030240202c010601600c4904500201186d012010b0c008046
  | 6, 4, 7 => 0x24020c48010082058058030360f0008046016e3c09035002011805812010005c70046024021c68010080799a88120980040201e60ce00c0406b0020118018080020106fa7860160480d00800806180580d0780040201860160481a801008e318058120102ec57004601600c04042008e2d805812010b7c0801e601600c0900403061d926003024004020596
  | 6, 4, 8 => 0xce048260350020118058127280202b00461d6048158010081658388da0240200082960c00490681c002011805a760240d402018672600c0900808e0118058037240200080460062740400108e1198018120100100c391609e04804056008205805803078005c800460163ac09008002ae180580302453820821601600d0d00800201183381241a0d4008046
  | 6, 4, 9 => 0x1600dcd00173201180181249c13000804609e04804001102d119080030240204e0d56016e60090080ac011805803024e5c2b0046016034b0808002085801812010bcdcb00c6006074008040b203182781272a0200080460f600c090080082a18059c4010004020df601604804001008ced8058030100058a0df60161b0ee8080021d18058124e4004020596
  | 6, 4, 10 => 0x169bc090043e016583001d0100c00080460165f8a700100807980580302802002018601600c1680500201180580306419800804601600dcf0080020118058033ee4ac20804600604804004030e75805803010005518df60160204006b00201180580328a0f022018601600c090080ac0a980580329c1040239c67361800e808002011805aab024144008046
  | 6, 4, 11 => 0x16049d08010881658308520100040201860062882a808002011805803468588008046016e80090080ac01180580303a5880080463ae00c091fc0020119080030240200216f60f600c090080020a98059c40240204834c601600c0900873e0418058030247dc2082a60f67100900812004180580313a3900080460b4180090bc00201186d0120980f0008046
  | 6, 4, 12 => 0x1600c04001008e9d9d30120100100c01e60162a409004030165805a25010004023a560169bc0901c0080618058520101440201860240200080474803180900852e0100800c601600c09001192321805803024e8c008c8601600c0400474437d8058030245380a804601600c090082840a58018120102402c01061607382904c002011805925024020022ed6
  | 6, 4, 13 => 0x16eac040e500201195100313a0200080464380d8090080020118058030247302080460e23680900800226d80580d0780040208160160cc0900800201199680305602000804601600d3980100816580580312c004020df601698409008002011805b510240d400804675400c0900800211183001206a0040218e601600ca2801008ea58058037500f0008046
  | 6, 4, 14 => 0x11804804001102031805803024020038446006048a70410880318058da02402022018675e00c1b0080840118018120100040200c601604804001008eb980580302420c2b081601600c093ad002011801a290100040200c6006048430080028a1805803064a0c0080460163c0040010e80798059e90243900088160065140d866002011805803024eb0020186
  | 6, 4, 15 => 0x55800c090010081658018920100040200c601600d8a8010081d18058121da2f000804601600dda808002011805803024004153b4601604804001008ecd805803024ec800804676200c0901c00201183604f0240200201863be83c090080020118018120100418e00c601600c008040a837d8018120106240080460163684e80808e0118090087600040237e6
  | 6, 5, 0 => 0x1600c090080022858058030104cc21004601600c043b900837d8090861da0200084460243b40400403003183001d0100f00080460242192700800201180580355c0040207a600602035801008e4580585d7700200080460e22a409008002011801bb702402000804601600d2e0080880618300120980d40201860f600c0900876c011836060024004020596
  | 6, 5, 1 => 0x162e049035002011805803010005e03bf648200c092a500201185180302412800804601600c09088002371805803024104023be60060d80915e002011801812010004023bd60b400c0900808e011805803024198008de6016048043bc008061805803024eec00804601600c093ba0020118058033ba5880087460c200c090660020118018120a2004021506
  | 6, 5, 2 => 0xc00484b0010086d983085201000402081601600c04001008f0d93680302402000844601600c780081200418058120102000831c60169840400403037d8a08120100d400804601600c04001008f09805803024f040201860160480408000201183001d0105a40080460167140900800201180580313a0200084460167a4b080808420597c803024020020186
  | 6, 5, 3 => 0x1600c09001008f1990c8030242f000804614600c093c50020118058030640206480460160480400124c0798308520100040237260ce00c0400403037d81b0120cc0040201e601600c008410086998000cf0240d400804512e180090080020118058120101580201e601600ca7041008d21805892010200008046006f10090080021198518030240200089b6
  | 6, 5, 4 => 0x3d213c438080022058058030104f1e6010654400c090010088b981b05d02400402059600606da0008002011805803010004023cb60160487684500201180182b0980f002018601600c09001088a51805812010010f81bf679418009008002011805bc902402000bc861b40480400108e119801bc70100040200c64aa00c090510020118018120020100f80c6
  | 6, 5, 5 => 0xc05840e80800201180583206a00457004601600de8008284011809008002a5c2200c60163342680800201180580d024004640446006850040010e80319e78670240d40080460160cc0403c002011801812098004223ce675e00c1584500201182d08c02402003804601600cbf001008ef980180831247400804601600c0900100861d8058032c2f34210046
  | 6, 5, 6 => 0xf600c090081380119eb0030242bc00804616000c0904c0880619ea80302402000804679e00c090087a80118058037a6020008216024020008047a407980583e07202000804601600cb10080020858f297a024020570046090048040010080a580581201055c0080460e200c09008002f4580194505611400804614612c04001008079805812034020008046
  | 6, 5, 7 => 0x9e0480a0080020118058121c82400801e601600c093cd00211190835302402000804637c00c0400403066d80580302402000bd960168f40400100807980580355c0f00a80460165e80911c15c011805803024f6000804601600c09001008f5d805a760240d4008046016368090e400201180181201000402391652204804004030d3980580302419800b016
  | 6, 5, 8 => 0x608c1e001084011801812056004023dc601600ca283c0021118388030242f0009066016048041c0008a318058030240041521760163ac190080020118058127b60200080460160cc040010081d180000b2a80d4008045000148040010085414058030240100c1f5601600c091920080618000120100040212c51467a409008002f6983d803024020238046
  | 6, 5, 9 => 0x1600c090e4002385858003024094008046006048040560880318bd012010004022466016710090080020a5805a1a4ce0200080460065f8a70410080319c182b0100040201e629e3ac158080020118058eb024070008046016048b10040300798058030280200080464dc034090080020118df0037ba020fb004600604804001008e758090080020100f2466
  | 6, 5, 10 => 0x241603700100807980599c01000402135601600cb0808008f8580580d0780040204460060d8290080020858058032c20207900460c200c040010089e98058030243900a80460c00740400100837d8058037c00200080460168b409008008061805803024021ef8046016f7809001008165801812106004021e3674c048040010080798058a9024004020596
  | 6, 5, 11 => 0x1600c090830ac111805803010004023e6601600cb08080843858018120020a82c80c60d813c09008002011805be5024020008046006048040470086d980182b08a0040200c6006049f20080020118058120100040212c601600df18080020118058da02402000844601600c04001042f8990801201018c0080463d2368090080021198018a20cc004208046
  | 6, 5, 12 => 0x1600cb112b00201180580355c19800804601604804001778011805803024004023ea60165143300100807995d8030240040205960167a409008002fa580596a0240d4020186016134768080020118300120980d4008046016049f400800201180186003a0040205960f600c090b4002011805803024f9c00804601600c04001186f8996b0030360f0008046
  | 6, 5, 13 => 0x6d4c15808002011805803024f344801067d800c0400100837d80597a02402057044601600c093c10020118059c41e00200201860168d0008045f407980580328a2680084460001b00900808e01140580328a19800821601651c0683c00201180581241a0041501e60160484f835002011805803024004023eb6000504290080020114018120101309e0106
  | 6, 5, 14 => 0x1600df903c002011805803010f3000810601600df88080020118018fb02439000804665af780900800201180580d02400402059601604876841008ef9805803024798020186006049f804c00201180596a6d40d400804601607404004030079805833010004020df6016049f78350020118058037dc0f000804601600cb13ed0021d1809023044020008046
  | 6, 5, 15 => 0x6048043767e803180580314e8342100460e200c09008002fcd9c1860010004020df64a6048040800020118058121da20c0080460167382900108816583001200201014859601600c0900802a1118580032c2130210046006020008041be0318058520a20044e0046016048040014561c98059c4024004020be60162600400100837d8058032c20116f0596
  | 6, 6, 0 => 0x24020008045180318580037f213000804601600cb1004030fe18058030d600408059601600c09008002fdd80183c0020114400c60b400c0404700837d80580314e1302100460060ac228010080418058120102416981060c004804004030fd9800070098004020df501603804035002011805803010004023f5601686c090350080618058034340f0008046
  | 6, 6, 1 => 0x180950080020114059110242780080460240040205903c031805803010004023fb60163680900812004180581201020037010652204804001008d398338120020102c81e60161b00900808e01182780302458800804601600cb080801e01183d80302488c0080460167140400100837d87600d0240200080461467a4090080028ad9fd00b01a0f0008046
  | 6, 6, 2 => 0x16ac8040040309e58059ff0100040201e680200c0900100816583d8080020106f81e601600c09400002085805803010004023ff60f6048040901000418058037fc02021004601600c090087fa01180582b0a420c008046016d4cee8080021d18058030240c86480467f800c090010088b98df0030100040219b60c200c0914e08201180580328a264008046
  | 6, 6, 3 => 0x80c1800e808002011805803024158022b960160680400100837d805b400a40200084464e2048040010880798e20120101600080460d8048040010880319080030240204e004601600c4e80828401180580302501400c0467067a415808002011801812010004024036216048040010080319038da010004020df601600c092b5008061a01003024004020596
  | 6, 6, 4 => 0x81600c158080020118058038140207900460b4230168080020118018080020106fb9160164b48480800201180580302502400804601600c0940800201180581201000440872601600d1383c00201180594501a02000821601701c2900800201180181201005823804601644c090080020119150122c80200080460d804804001008d399080031240204e0046
  | 6, 6, 5 => 0x1600c090010090358018120f00040200c60160480414b00237180580301000606004601600c020183ea37d8058030102407907460f600c0404700837d80181267c00402038601642c09083002011805803024538021af601600c780660020858058032fc00402084600002c1e0010081b5401a890240040205960167a40400100822d805a7606a004020df6
  | 6, 6, 6 => 0x9e048040350ac0118058030240046415260165a80903500201180580302400402152601600c09200009045805c100a402093804601600ca703200868d8519e90240200088160240201a98900201183886c0240200201860ce2480403500201180580302402000c0f60167a42905100201180d8120100040240e6036048040040300798059ce654020008046
  | 6, 6, 7 => 0x60497600100803180580302505000804601600c0080482637d8059c41e002000804601600cbe00100837d80580353c02000821600604a09008002111805923024020008046016048bd8080ac0118058030240200207c601600cbf00802a01185800302413048010601600c3586e00804180585210659c008046016154090080080618058030101ac008dc6
  | 6, 6, 8 => 0x160481a80100905d8058030240209e13f65ee0481580800201180000b0281a40080450160482b00410216580580347c0200a8046016dbc090bc0020118059070100040201e600019c090350021114580032fc13000804601600c0e808002085801a402c202021004682c00c09008002011805c150240200080460ce5e809035002011805803010810222096
  | 6, 6, 9 => 0x28a06c0683c002011805ac4024020020186472368090080021118058125d82000080460060485e0580020118301250560200080460c004804001008fd98018600561140080460165a81a80403037d8300120380040201f60c01301a80100837d80580302402000872601600e0d00800201180103302402000804683200c09008138011a0c003024020558046
  | 6, 6, 10 => 0x1600ddc0660020119260030240200084460060d8090830020118018f001016002010643c00c090080080618059620020103a01e601604804004030c6d97c803010004020df601600cb103200806183001201066800804601600c0900883600580580302419800a4b601600cb1001008fe18759d20560200080460165a9e3835002011805808002ef0020df6
  | 6, 6, 11 => 0x1600c008045f50858018120100052c04460160481a80100908180182b19611400804601600e0f8080020118058030020120f0df601600e0e80800211182d0030240202382960060480400159a031805a1c28a0f0008046016048040010082b1805ad420e0200080460240ac04047008079805803024c8c0201860167100900800e0118058030250700a8046
  | 6, 6, 12 => 0x4da71009008002011805803024538648c8601600c0e00100822d85481201027002018601604804082008079805a0f02400402423601600c090880020118058030101ac0093f60160480427200211180914e10c1040201e601708829008002011805803024ad400804601600c0920d00200183014503a0200080460240202c08000806180580325e0200082a6
  | 6, 6, 13 => 0x1600c0080485237d805803024834fbc2860169bc090080887c180580d0245380080464200487680813801193b003024020238046016c78090081000418058eb0020102c8df601600c090560081658058032c2108220596006048042c300909d80580302509800804600607404001008d39908003024020024256016f780900800292d805803848020008046
  | 6, 6, 14 => 0x160480408000226d8058032c21b8210046016048008041230b18058a902402022018601600c091b30020118090080020121580c601600c008043ea37d8058034680480082a601600cc900100837da150030240200080460020102c8df03c03180904d0980040201e601600c1920d0020a98059ce1240d40080460160487684c0080618018f00100100c00c6
  | 6, 6, 15 => 0x1600c0900800235580580385c02000804601600d068c803037d80580303a07002018601600c040010428258388030241300082a60e21b009008002011801808002010e580c62f413c090080080618058080d60040231b685a00c090081380118058030104ac0082a61d6048228010080318059540100040201e601600c1900100885d80d8120100040201e6
  | 6, 7, 0 => 0x16368090bc00806180181286202000804601600c78045002011805803010004021c3601600d1e801008165805803024022183f4601600c7831500201180580331002000874601667c090080021118059e95560200087461467a4090080021118f481201000515af6601600c0942f002321908003814020fb004601600c09001008b8d805803036004020846
  | 6, 7, 1 => 0xc00200e00100837d8058128660d400844601600c780080030c98058032c20f0078046388048040560080318398120100100c01e62c20d82e8080840118058030240204807c601600c4806b0dc041827812728020008046016bdc0900800806180580307868800804601600c0914e01e0a98059c428a0f0008046006048042770080418040581001ac008046
  | 6, 7, 2 => 0x16048040470090d98df0670240d400804601600c043180020118058120100105401e60160c906801008079805c350240200080467361800901c00201180580302483400c346016048418010084d58059e9024021dc881600002c040800d6041436012010004020bf60160340900808806187582b01009c0080466de0480400100803180580313a2f0008046
  | 6, 7, 3 => 0x1600d570a70020118f481201000440af660160b009045002011805aae01a0f00080460c00740400100804180580387453800804601600cf300100837d805b6f024020b700460b41800920d00232180580302402000c39601600c008040b222d805c3802402057004601600c090010090dd8058120100040231b6016048043b90880798058080020102b81e6
  | 6, 7, 4 => 0x16034b094e0020118058030250ec6401860e24440900800226d8548120100044e00460167a40900800225180580341a268008046006048418580020118300120100044d88160240202201803c0318058030249a000844601600c090660021118058520640d400804600025c090080020114090080b02000080460c0074040013640118058120d2004570046
  | 6, 7, 5 => 0x604804004030bc58058124c4834008c860ce0481a96900201182d060024020008d5601600d9180403037d8059e902420c408186006048042770021118338031e002000804601600cbf0010881658058121da834008c8601600c538080840118018120100040243d6016444090080022058058120102b86e0c8601600c0943c00201180580314e020210006
  | 6, 7, 6 => 0x1600c0944100211183001203800402074601600ca70c900837d84601201000402029601600d0680119037d805c400240200080460c05b4090080020118bd04f02402000804601625c090080020118018120100061fc3e6016048b20081040118058032fc1b80080460060485980808e011805803002011ee0df609e048040010080798300120385a4008046
  | 6, 7, 7 => 0x16738290080ac0118058030240200244460f600c008040b237d8059dc056020008046016049341c00086fd80181201001c0200c60c05840901c00201180181b07800402081600604804004030785805803886020023f86016184040010084d58058da0242f000804601600c0944200201180580302402002018601600d148080080618018121f2004020596
  | 6, 7, 8 => 0x1600c040011aa37d8058032c2020222de601600c0444900882580580389002000804601600cee81c0021d180580d02402000844600711c090080020118019ac0240200082a60160200080488c0798058032fc53821004600606c090082d001180580328aba400804601600db500800201180580328a00402000601600ca280110811180580388a020008046
  | 6, 7, 9 => 0x1603404001008f018019610101081080c601600c0ec4c0020118058030240100c01f601600c3700108837d8058030020842cafa6016048040470080798058030243904813f601600e2583c0020118580030251280080460c0048040010521118090080022d80202960163acb080808401183d8031e00204e004600627404001008031805803002011718df6
  | 6, 7, 10 => 0x60480400403073d80581201113800804609e00c090830021118300120100040240460240200084403c0318058030243916f81063d213c090080ac205809008002010148bf601600d4f001008165830012038004020df601600c4e8830020118019200101300080460171340900800806180588c02402000a2b63d2048040011020318058030360040207a6
  | 6, 7, 11 => 0x65141e0010080318018120102700245163580480400100807980580d0100f000844601600c83801008165801c5002402000804601600c0400189e01180581206a15802059601600c093cd1e401180583328a0f000804601600c090085e6e598058030240059604460060480400403078d8548120100040242560060481a8f9002011805803010240210216
  | 6, 7, 12 => 0x60480404708c3218058038aa20c0080460060480404700811980580346800402454601600c0900802b0c980181201011c2200c600002c018082660114058080023c83a01e601600c090088a60418058030251480201860160200080469007980580356c1b80080460060ac2600100821180580d02402048010601604841801088079801812010004022f16
  | 6, 7, 13 => 0xc004a0281c00201180587002414400804601600c094560020118058030240200831c601600c780010090798018120020101c2ef601600c0914e082111805803024020008046016738288010084d58058120100055981e601600c0900800200180594507820000804601600c4806e02037d8058030101ac2081060e200c0904c002dc180581279a200008046
  | 6, 7, 14 => 0x2f40480418915c0118058520a2004920046016048041ec0080418059450340f00080460163acbf008002011851a6f024020020186017164090080020118058038b002000804601600cb1001084085a2b8032c2020fb00460e200c1904c00201180580328a7980080464a600c0900800806183881201000402183600002c438080ac2054090081200400f00c6
  | 6, 7, 15 => 0x17134090080020118058030361980080460b41800e801008165908060024020008d568b81800900800201180580328e0480082a601600c0411d002011805803010158023a568b6048040010080798058030240040201f60e21b0090080020a58058030100100c0df601604804080008e598058120101584084460160cc0900802a011a2d003056020008216
  | 6, 8, 0 => 0x1600e308080080618620030241300080467f400c0d83c0020118058033cc00421004601600cb08080844998058038c00200084460067804d008002011805870024020a1804601600ca28010881e98058038be0202100460249100080403c03183601201027002018601600c0920d2863218058871060040208160c0074040018bc0118058030240062e82a6
  | 6, 8, 1 => 0xf600c0900800211180400108837c0f00c601600c090080025498058038ca02000804614600c040010091919d306002402002018601600c0900f19004182d0600240200080460163ac0400108837d8058030240202b04460060494e04c00201180585201118c0080460161b0090080880618058030100040205f60060480400403118980580301010925b596
  | 6, 8, 2 => 0x171a0090080ac111805c670240200084464a600c090080020118380126180040200c60b41800400403037d80580303a23400804601600df68010e81658058034b8eb0008046006048040017a411180000b0060c82082a501600c0411d15c041805803002c0c2cb10602408c110010840118058030101ac37010601600e330080020119a00520100040200c6
  | 6, 8, 3 => 0x1604804004220079805c67024a5800804601600ca28040301798058520cc0040201e606c0480400104207980596a02409c00804601600c1e00f0080419c18030560200084460060ac260010081e9805803468e680080464aa00c29008002011805a67024020008046016738a38b70020118090081f31a40080462fc2882a8080020119298030240200831c6
  | 6, 8, 4 => 0xba020008041be031805803002012358df601600c090150083218360120100044e004601600cee80878006190800b01a0f000804601600c83c6a00201180580815c0106fb47601600c0400108822d8058030780040228860b41c4090080ac011805812010240f6010628e33c090350020118058031e0834008c860c200c0900808e0118018360a4020008446
  | 6, 8, 5 => 0x39c06c2900800201180580318a020008046498048040800020118518030243e800804601600cf30010089598059c4024020a581067f400ca281600201180586c02402000844600002c018990020114388030240200090664e204804001102d1183381206a0040200c601600d1e8081200418018cf02453800804601600cbf1f708201180580328a198008446
  | 6, 8, 6 => 0x65840446d0080318058037a002002018601600c330010841119c182b01000457004601600cb1001008ea594d003024020023f6601600c1e00101e1118058030101082235960160480414b0020a58090861da8340080460171b009008002111805803024004022cb601600c8380808806180006003a02002018549800c090830020118760120100040201e6
  | 6, 8, 7 => 0x16dbc0900800806180580328a0040205e601600c008040b2d218058120100040247160161b0090081200418058030640100c059601600c0e8e4002011a34012010005e400c64dd1c0090080020118019ba02402002018640e02000804554079a3784f02402000804601600d570080020858058033fe02000844601600c0946e002111800012010160400105
  | 6, 8, 8 => 0x1600c0947400285d8018124d00040200c601600c0e808002111805803024005841d4601600d3622300201180580302453820aa3600006c0683c0020114058034b2b7000a5660060480447300201180181d0100044e0046006f10090080031c98058030240200202e6016738290080020a98160120560200080460f6710090080080618058038aa220008046
  | 6, 8, 9 => 0x161800e808002011801812010d744e004601600c092dc00211180580328a0200080060171d80900800201180580328a29c21004601600cbf16200201192900370a02000804601604804001176011805803024004020be61471d40900800201180580303629c00804601606c0683c0020118058031fe0f000804601600c0900827e2858058032c40f0008446
  | 6, 8, 10 => 0x1600c043ed002f0180585d010004022aa601600c090010091f1805b405560200080460b41800e8080021118058030100042100060163684e8bc0020118018120020110700c60240202c001008e91a3d8030560200080460e204804001052079805c7a02402002018601600c330010889598058030240042247968f000c09008002011805803024004024776
  | 6, 8, 11 => 0x160480400108860d80580314e02079004601600c090080882a18058120100100c050601600c092010887a98398030240202201860c2148040019000118090080022700218360171fc090080020118058032c2021f681060160480404403007980580d10a0f0008046016034090830020118058030251f80c341601600c040900211f5805803010b7c210046
  | 6, 8, 12 => 0x167a40900800220580580314e02007804601600ca283000201180580302402070818601600c092010020a980580302453807844601600c0e808284011805c7a0240200080460e27a4090080020a58059c402402057044601600ca28a700211180594501a0f0008446016048040901004fda4081206a0040200c600604804004137095805812010011698186
  | 6, 8, 13 => 0x7265e80900816c01180580328a0f000800601600c0948400211180000b0060c864804501600c093cd00201180581201020008044601600c09128008ef980581274213000844601600c0900800320d80580328a004108596016248040010880798058030240040248260f67100400100837d8278120102dc0080462fa0480409c15c011801812098004023ce6
  | 6, 8, 14 => 0x4204440900813801182d0120100040212c60b43680900800211182d00b10e20c00804609e8fc0900800201182d00b0240202b044601600c090830ac01181b0120100040242b60163680900800201182d0120102702b004601600c5384208201180000b02455c0080450161482880100922182d48702402000804601600e4300800201180581290a0040201e6
  | 6, 8, 15 => 0x56148260350020118058030240203e010601600e218660020118058120100042248a60d813c090080ac011805803024020480a16558048040ae0083718058030643900080460c0048c101c0020118360120100040200c6016048042720080618058030d61b802018601600c0948900201182d06028a0f000804601600ca293b002011805a1b0a40d4008046
  | 6, 9, 0 => 0x160480400179123990817a0240205b004600002c090080ac0a54519e90240202b081601600c1e00100923580580328a21400884601600c090087e8e598058030240203e31c60c00ac1a83c00201190812d0240204e004601600c0900100923180580302402000c8b601600c0d80800208580580314e0f007804655800c0900800806180599f024020020186
  | 6, 9, 1 => 0x165a8090010083058e20120100042200c601600c3700403037d805812010ee40201e60c00480400100809180581292202000844601600c780e40020a98058030cc0040228861b40d80900800201180580328a010420186007241220010080318058030242f00082a64203680900800211180580328a29c5300463588700900800201180580391e004020596
  | 6, 9, 2 => 0x2c090080083d54058030240209e01060001680900800e0114e20120102400800c601600ca2801054ea594d0a902402002018685a00c090081560118058033ba00410859601600ca28d800201180d81201020000804601600c090bc0020858090080080600f00c60001800e00100837d4058030241980080060069340904c00201180580302402000c926
  | 6, 9, 3 => 0x1600c4f8010081658be860024020d9004601600c090081204fd80580328a0100c07a601600c0900801e0a98090080020100f00c601600c0404208208580580328a3f400804601600c091b80020118058030dc004020df60b4180090660020118300120100040202960b425c0900800201180580d02402000804601600d2883c0020118389c4024020008466
  | 6, 9, 4 => 0x1600d1a004030be98058030248341501860160341e001008a2180580303a020008d56006048040011368d58058030240055185962fa180090080021118018120020112c0be601724c0900815c01183001201000402183601600d5703c00211180580353c834008c8612e048040010086d980580341a005840df60060480438d002011805803452538208046
  | 6, 9, 5 => 0x1600c04001042be9805803002011e1859601600cfb84100837d8059e90240206e018601600c040040311f580580302525000804601600ca286600201182d0600240202b004601600c008040f43a582d08c02402000844600002c018120101f142d0120102d802010601600c008045802f980192e0100040228b60163ac0400100837d8058030240202b0046
  | 6, 9, 6 => 0x1600c0900827ec718058030240224b804601600c3586e00204180580329c0c820844600002c0183c02a01142d0600240200082a601600c090080202858a283c0020100f00c601600ca28a7002011805803024021dc844601600c090080082a182d06003a020008046000230090080020a540581201000402496601600ca28085be04180580302402000c956
  | 6, 9, 7 => 0x1600ca29b100211180580355c0f000804601600c0900808806180000b006048040a15
  | 7, 0, 0 => 0x5ce02c018120100100c380b02414804001008d11cdf003056020008041bee02c0181201126c00804701600c0949a01000402380b0065b40e808002011c0580302402000c99008e02c018124460040208170167386d012010004023800016048041c00086fd80580393004804001008eab001812010004020dc701600c09001008f682cb80b0c004829008002011c05803886020008041bee00c09086010130008047
  | 7, 0, 1 => 0x1600c09008002011443c9f01604804001008079c058030240040249e0b2f274018120100040200c701600c0900810000422380302402000804638031c2d07b00604804001008e02ce21dd02402000804701600c090082d20100c385a016048040010ac011c05a6a0a4020008040e8e000058030240204801066c002c090080020100f380302402000804938b09c059e900604804056102e02c01852010058008047
  | 7, 0, 2 => 0x42002c0681201000402380b3d2048040010ac205cdf00b1d604804001088e02ca38120100040201e7006048040010084fd2c380b006048008041908b9c0000b12a04804001008c0480400115c0104080c701600c2900807800422380b5640201e001008079c058120a45381a801008eebd080030240204e0047006048040b700201006380001604804001008765805803468048008040b2e02c0181203a004020597
  | 7, 0, 3 => 0x16000c0904c002cdc0238030c0048040010080e1c0580328a0f000804190e02c018120a402048010742000ca281201027002385a0c004804001008079c05803024c8c008041bee02c0182b01011400804701600c0900800211145b80b0c004804001009291c0580394604804004030e02c018129440200080470172840181201000402380b2f4048040ae008119c05803024004021f00b2e02e50003024004020597
  | 7, 0, 4 => 0x161740900800201023387101636809008008061d9580b3d204804001102e000058030247c4008046017294090080020100f380b02402000c5d008079cdf00b00602035801008e02c0181201000415059701600c4380810600402380302483404058002011c0580306402000804030e1c40181201000423081701600c0900800313c02380014600c09008008061838803024130008040b2e00c040010840106f80c7
  | 7, 0, 5 => 0xb45e830012010004023800016738290510020118019450240f000804018e02c0181295202000804738c00c0900800201006380b006048040040e8061c058030252a004001008e02c0181201011c02044701600c0400100837e53b80b74000c0400100837dc0181b0240201a801008e02c0181214e020008447016d443001206a00402380b0060482c001008165c0181294c0202c001008e02c09008002011fc01e7
  | 7, 0, 6 => 0x2c0197e0100040230000060480400100882182d00b11804804001008e0000181210c0d40080468d000c0900800211006380001600c78001008165805a5a00604841801008e02c01cac0560200080470060480404c0b000402380b010004020df03cdc9c0580d06204804001008e02c018120380040201870b400c6d01201000402380b956048040018ba011c05803010004020df954e02ce717a024020570047
  | 7, 0, 7 => 0x16048290080022b802380b3d2cd809008002011d3b06002402026001008f2b8058da02402000804701600c3004d01000402380b006020008041bf085c0005a0c004804001088c16801812010004022c2701600c090080032b402380b0060499f008008061d1c80b00604804044030e0002d0120100045b00460ce00c3001201000402380b0063c004090002011c059ce0ba04804001008e02c090081000040231c7
  | 7, 0, 8 => 0x1600c090080032c002380b00602000b0308837dc058030a402000874088e02cf4812010d9c00804700002c019dd01000410b00b006048040010092bdc05ab20100040207403ce2c00580303a0200080470001c46d01201000423300b71e3ac09008002011c058030240100c059846e00c300120100040200c70b402c0900815c01008380001600c0921800285d8059e900604804001008e00c09008002010cd80c7
  | 7, 0, 9 => 0x70280902b01000402380b006020009f600837dc05803024a5800804516e02c019450020103a0c87016048040350080600f380b0072cc09008002011e4f80b00604804047008e02cf48031240200080470e202c0189d010004023b6001600c0900808e011c058032fc14804001008e1c40181296402000846701600d2c81201000422380b00604a58808008061c058032c204804004030e00c09008002011a200c7
  | 7, 0, 10 => 0x160480400115c01252380b00604802081030165c0580309a02000841008e02c0180896e004020df7016584090080020840f380b00604a5b008002011c058034480205b801008e02c019dd0240043a059796a02c018120020102cb80b00604914808002011c3380302402000841008e02c01b230020106fb107006048a703500201006380b006074a7008002011d0800b1d604804001008e02c018120100065a0047
  | 7, 0, 11 => 0x97602c0181201000402380b2f4049ca80815c011d488120100040200c69ce00c090080020111000c70167100902b01000402380302402000841008031c058121da0200080403ce00dbd81210c02000804701600e5d0120020102cb80001600c090080028a18058da02402000804190efe8058120100040201e701600c780e301000402380b00604804001972011c0580302480000804846e02c01cb8024020008047
  | 7, 0, 12 => 0x168090080020105fb00001600d1f00800201180580302402002018978e00005803134020008446016048040900080400f380b3d204804001009239db700b0060c804001008e02c01812002108021f5701600cb085201000422380b2c2ac804001008079c05ac638804804001008e2c0018120980040204670165a8a281206a00402380b006048040f2082011d080120100040201e018e02c01808278f30008047
  | 7, 0, 13 => 0x60486580800201006384f00604804025002011c0580328a58400804190e000058030249100080460060480409000204006384f00604804001008165c5180b00604804004030e02cbd0121da02000804701600c09008002d2402380b006048040010092fdc0000b47e04804001008c16805c7502402000804701600c0403c0d600402380b006048040010092f9c0580302424804001008e02c0180897a004020df7
  | 7, 0, 14 => 0x1600c0920d002011df3b9b01600c09008002011c33803024020008ae008e2c0e700302413000804701600c3001210600402380b0060480400101e111c3880b3d204804001102f304058030240200080470b400c0901c00201006386100604804001008061c058600a40201e001008e81c05803010004020df770602c018120020102cb80b8e000c09008002011c0580302402000804980e02c01812010004083c07
  | 7, 0, 15 => 0x42000c0900813810802380b0060c804001008205c0580302402028804030e02c0181210600402344700002c090ed01000422300b00646409008002011c0580309a020008ae008e1c40580302400402294701600c0916401000402380b98400c09008002011c058eb02402013801008e02c091620021080201e700604804001008c2006380b0063c106808002011c059c800621c04001008e0000581249c020008046
  | 7, 1, 0 => 0x1600c092bd0100040238000063ac15808002011801812010624008ae008e000b501206a0040200c60b402c090080022d80238030240200089c008419c0580302402018001008e02c018120102b8790047016739128080020106fba1001644409008002011c058030100f000804510e840058030240219b804701600c0908606a004023803024020008ae008031c05803010004020df988e02e61803024020008047
  | 7, 1, 1 => 0xe202c090080021100f380001600cef0080020118058030240200080484ae02c018120031f8022fa70160480408000210402380b0240200080403d31dc0580398c04804001008e6f8058030240200080470165e80900815c01064380001600d2a00800201182d00b0c004804001088e02cf48030100100c0df753402c01cc501000402380b006048190080020a9c058030240040241e020e02c09008100568008047
  | 7, 1, 2 => 0x1600c09008002010ccb80b006020008041be079c0580302402000804996e02c0181299400402059700002c018120100052db00b00604804001008385c5800b006774040010e8e840018120102700200c701600c0901c00201040b803010004020101be031d080d600604804001008e02c01812608004024c9701600cb097e0cc00402380b00732009008002011c0580310e0200080408ce02c01812010240400107
  | 7, 1, 3 => 0x160487680800227002380b006774090bc002011c3601201000402046018e6f80580312402000804701600c090a701010402380b0060480447e008061c0580302402000804620e02c0181210600420804701600c090410083200c385a016a4409008002011c0585d02402000804190e1c4058da02402000846701600c0900800333022380b006048720010e8041c059e98d004804001008e168058030100040208b7
  | 7, 1, 4 => 0x1600e6916101010802380b00604804001009345c019dd02402002018018e02c01cd00240200080470060480404c0020111c380b05614804001008079c0597a006020008041bee02c01ccf02402000804701600c0900800333802380b006048044cd002011c058030101ac008040e8e02c019dd29c0200087475d602c0181201000422380b95600c0400100837dc0581201024040001020e00005803056020008216
  | 7, 1, 5 => 0x2c018080021106fb0004e200c0900800201180580313a02048001008e02c0181200270802059765602c6d01201000402380b0060ac040010087b5c05803024020008210b2e02c0181216a02000804714600c0900800201244380b0060481e001009085c058030245380402a030e02cf48870a402000804700002c0189d0020102cb00b0c0148040010081d1dfe00b00604804001008e02c018120100100c0df7
  | 7, 1, 6 => 0x6048040019ac01006380b0060484180115c011c2d00b0240200080417ee02c018080020103a288701600c0900800241822380b00604a6a808002011c058030240208e801008e02c018120020102ca09701600c0900889200402380b00681809008008061c0580302402000804442f3500580302400402059701600d0a087010004023a7e01600c09008002111c058030240201a801054e02c01cd3024020008047
  | 7, 1, 7 => 0x165a80903500210802380b9b400c09008002011d5100b006020008041bee02e6c803024020008047016ac80400100837c0f387101600ca283c002011c0580302402000cd8008e02c01a140240200087470e202c0900800201028380b0065840406b002011c058030240040222b0b2e02c01812010004024d7701600c09223002011a63803024020008040f4031d4d00b00604804001088e02c0400100837c0f48e7
  | 7, 1, 8 => 0x14600c090081f400402380b007028040013ec011c05803024020008040dae02cb50670240d40080470170e00681201000402380b11836809008002011c5800b00737004001008e7a401812010004021e3701600c090080021110bba1001600c0914e082011c2d00b024020008ae088e02cf4812010070008047016cd8018120080602cb80360406c09008002011c058602c214804001008e02e6d8030241b8008047
  | 7, 1, 9 => 0x37c02c018080080606fb80b00734809008002111e6f00b00604804001008e000059e9024004408596006048b102301000402380b006048a70410090a1c058030240201e001008e02c01aae3ba02000874701600c090080020126eb80000000c2684c00201142d00b00607404004030e1680586c0240200080470173640189201000402380b0060480403c002001c0580328a004020c81bee02c01808002270020df7
  | 7, 1, 10 => 0x47200c0900800227002380b00604a6f845002011c05803010004238041bee1840181201000402372701600c0900808e0102cb800016710090080080618058030100100c0df620e864018120100044e00470165e8090010081640f380b3d204804090002205c05803024004020180b2e02c0196101000402288701600c7582b01000402380b00604833001008d65c0596a0240d400804018e2c001812098004020c87
  | 7, 1, 11 => 0x42000c0900813801008380b006048158bc002011c0000b3b804804001008c000018120561140080460170400185201000402380b00604804001009385cf480310e02000804018e00c090010081640649c701600c0400108837d3d380001600c091d800232180000b006048008c83a8c000058120021102c81e60161480400115c0103a380b00604804169002011c0000b00604804142008c00e700120100040200c7
  | 7, 1, 12 => 0x9e00c0900806a004023a7101600c09008002011e7180b00604804001008e6500580d02402000804765602c018124bc00402380b0060489e001008165c0580394604804001008e02cf4808002010408df701600c090080f0004023803024020bc001008031c0582c02402026001008e02c01945024834008c87017388090080020100f385a3d218009008002011c5800303604804001008e02c090081200042201e7
  | 7, 1, 13 => 0x1600c090080020103a380b00715404090002011c01808120160008041bee02c090320100040201e701600c0931a01000402380b006048bd808002011c018120101309e001008e02e728030240200080470161c0a281201000402380b0240200080403cf39c3880b1b404804001008e02e72003010004020df754402c090010081640f380b006048c784c002321d7580b0c004804001008e00c0d81229c020008047
  | 7, 1, 14 => 0x1600c093cd1200040238a300604829008002011e4080302402000804018e02c040010081106f81e701600cee812010006193a1901600c09008002111d080710060485e001008f398058030240200080470e200c0900800211822380302421c04001008031c0001b01a04804001008c000058120dc0040201e6016048040010088ade4380b2c21480400115c011c058032c258804042008e02c090011380102c81e7
  | 7, 1, 15 => 0x165a8018120021102cb80b66c048008040b308dc058030100f0020181bee02c018080d6004020df714600c0900800201178b8b001604804004030079c05bde024020008046b2e0000181241a0046400c60165a801a7301000402380b0060499f008002011d1c80b00604804001088e02c01812010011e4018701600c490080020103a380b28a0340914e002011c0181201000422059018e0480404c0022700201e7
  | 7, 2, 0 => 0x16048a70080080600f38000e0048040010080318058030252c404001008e02c30052010004020df7016a100914e01000402380b0065f80400101e011c0000b43804804001008c2c0018120980040218e701600ca283c12000402380001600c090010085218059e900621c41801008e0000587009a02000804600002c0184d0980040230004321800900800201182d00302400402059018e02c018120020102cc237
  | 7, 2, 1 => 0x53002c0181d010004023c9f0e200c09008002119c00003024020008042a0c00005803010240080df628a06c090080020100f380b00604a74808002011c0580302402176001008e02cf4812010130008817016048042b00020100f380b0240201a801008079c058030253a004001008ee6c2d06002402000804701600c9794e01000402380355604804001008031c01812010004024e7018e02ca7803024328008047
  | 7, 2, 2 => 0x1600c0902b08a00402380b00604804035002085c05803024800020180b2e02c018120110c00084470e202c2e81201000402380b00602000c7e89e011c05803024020008449d4e02c01a340020102c8df70165a80903500201008380b006020008041bea21c01aae03604804001008e02cf48121da0200080470162300182d01000402385a01600cff808002011c058032c224804001008e02c0920d0100042201e7
  | 7, 2, 3 => 0x6048040040307a806380b006048040010093adc0597a024020570b6008e02c0181260802000804793a00c3001201000402380b006048040010092f1c05803024010220180b2e02c0181258e0200201870160480404c0021100f385a01600c09162002011d7580b024020008ae008e02c018870100042b00470b402c018121c000402380b0d805004001008119c2d1be0c004804001008e02c01812134020008047
  | 7, 2, 4 => 0x2c018122bc00402300b03603409008002011c000032c20d804042008c02d48812010004021b670173b80181201000402380b00734809008120041c0000b00627c04001008d27c0580302402000b70701600e768120100040238120107013b801008079c058030100103a0181bee02c018129d81440080470167107800800201008387101600c0925e002011c058031fe04804001008e28c05803024020008047
  | 7, 2, 5 => 0x161c00900800210802380b0a4020008ae00837dc05803024834008c8018e02c6d012010240008047000948090080020100f30030240acc7808002011cdf00b02402000804466e02c090520100d4008447016048040800dc00402380b024020008447e8079c058030240202380446ae02c019dd0240203a804700002c6d0120020102cb00b0060498b8013ec011c0599c00614804001008e00c090086ba160008047
  | 7, 2, 6 => 0x43202c3001201000402380b006049bb001008165c058039e004804001008e02c199dd02402000804742002c968120100040239610ba04804001008031c0580306402000804088e6f805803056114008047000368090080980040230030c0020008041be031c0580329c0c906801008e0012a8030240200080460060d8090080020100f380b0073bc09008002011c059e9006020008041bee00c0400100866c6f80c7
  | 7, 2, 7 => 0xce00cee8120100040238b00e200c0904c002011c0580328a1301e001008e840018120100044e044701600d1a01229c00402380b0e004804001008031c0580302402000c7e008e00c0908f0100f000804701600c09008120011cb39e909e00c09001008165c0580302400420804190e02c094f10100040201e701600d2c8080021106fb80b0065840400403037dc05803024c5c04001008e00c0930c0100100c00c7
  | 7, 2, 8 => 0x1604804001008205e4380b8de00c09008008061c05803024020008041bee02c018120102b83a010701600c09008002010a839be01604876808002011db000b00642404001008e02c019dd09a02000804700002c092680020100f321001600c090080ac011c0580302402000cf3008e2c0058030240200082a701600c0901c00201022380b0060490c001082111c05803024020008049e4e02c0194e064130008047
  | 7, 2, 9 => 0x165e8090081202b802380b00604804001008441c05803024e8404001008e8403d80302402000804701600c090510020100f380b006048a70080020a9c0000b00604833001042c00c040010820106f80c70e200c0914e09800402385a0c00480403c002011c058030244ec04001008e00c0900113801023059775e6f80182b01000402380b0060480434d008061c058030240100c3f80b2e00c090080033d00200c7
  | 7, 2, 10 => 0x420180090080020100f380b00604834801008119c2d060024020b4801008e00c090080020102323570165e8018120a20040238000240213b8010080798058030240209e00193ce02c018129ec02000804701600c090080020106bb80b006048040010093d5c3d80302402000804850e0000585d02400402059601600c040016920106fb80b00681809008002011c018120100042200c46ae02c01892010004020df7
  | 7, 2, 11 => 0x160487680800201110b8030240200080487c031c0000b00604828801088c02c01cfa0240200080470163680920d01000402380b0065841b008084011c05803024020008049f2e02c01964010004020df70060d80900800227002380b9f000c09008002111c05803024020008447c4e02c018120100127b81870167a4090010081640f387101600c43808002011c0181205602000844470e02c0182b72a020008047
  | 7, 2, 12 => 0x2c0180800201148300b4aa00c09008002011c05803024004230440b2e00c0902b01000402038737c02c018080020106fba5201604804001008079c0580302402000cfb008e1680186002407000804742000c6d01201000402380b2f47a409001008165c2d00b00607404001008e02c018126ce00402059743202c090080022b802380b2d400c09035002111dc180b39c14804001008e840bd060024020008047
  | 7, 2, 13 => 0x9fa02c018120100040238710060480400108c165cc280b38804804001008e00c09001008164062c2701600c092b50020100839be01600d03008002011c3080302402000804088e000059c402402000804601600c09008008061df380b006020008041bec41c0000b00604822804030c02c092a00100040233c7006048040019f8010063a1000604804001008b09c2d060024020008040e8e00005803064004208046
  | 7, 2, 14 => 0x1600c2682b01000402380001600c09008002a8d8058032c2048040047f0e02ce20120a40200080470ce00c0902b01000402380001600cbf03c00201180580341a0f000842008e02c0181241a00402084742000c3001201027002380b00651404001009085e5700b00604877801008e02c0181201140000804701604a7f8080020100f380b010004020591be079e7f00b0ba04804001008e02c018125be004020597
  | 7, 2, 15 => 0x163ac0900808a00402380b006ac809001008165c01d0202402000804018e02c0181262e0044e004701600dbd94507800402380b006048040010091c9c05803024130008c8020e13c0181229c02000804701600c09008002110dfb80b0e004804001008041c0580302540404001008e02cbd01241a0205700470060480428300201006380b0060d809008002111c360600240200080408ce02c0183c0020106fc217
  | 7, 3, 0 => 0x1600c040019b00106fb80b0240213b801008079c0597a024020260ae008e02c018ed064020008047017410018120100100c380b00604906a18002011c058031e002000804992e02cb501206a2dc0080470161740920d01000402380b0060480400100940dc058030020102c8df412e02c01808892004020df701600c2603c0021080238b000604826090002011c0580302413000804108e02c01812010004020be7
  | 7, 3, 1 => 0x1600c0921809800402380b0060496e008002111c0580302402000804790e02c018120101100c1f0701600c0920d01005402380b0060200084442e37dc3d803024004020100b2e00c09008a0e0040200c70161740900809800402380b00604804001009419c0183602402000804502e02e8280302402000804737c02c090010081640f380b9b200c0400100837dc05803024020008044f0e02ce70030241b8008047
  | 7, 3, 2 => 0x1600c0950a0100100c380b0060483300100861dc058030020100c0591bee02ce28120560200080470160480400100807a15b80b00658819001084011e5286100604804001008e02e3400302400402059776202c090080020100f38033ba0201e001008031c0580302453a84801008e00c1b01201142000804716002c090080020100f380001600c090960020118058033fe0200080436ce00c0903c0021040200c7
  | 7, 3, 3 => 0x16049cd0080020100f3ae701600c0400100837dd080030240204e0ae008e02c0181280a0200080470163ac09008002011c4b80b024e8404001008111c0580340c0201e001008e02c018122f0004020c8716002c0181201000410b800006048040580080418300120100d400804018e02e71003024d9c0080470160481580810000402380b0063c00400100870dc059ce00614804004030e02cf48120100d4008047
  | 7, 3, 4 => 0x1600c092c701000402380b00604804001088c05c5800302483426001008e02c018120100105d018700606c0900800201219380b00604900001008165ce200302402000804018e02c01d0e02402000804701600c0914e01000410b80b006048b203c002011c0580302402000804a1ae02ce705201000402018701600c09008a1800402380b0060740400100942dc0596a0c00481a801008e02c018120020102cc2c7
  | 7, 3, 5 => 0x1600c0900800344402380b006020008040e837dc0580302429c1e041008e02c01808002108024217006774040010081d006380b006048040010080fdc0580301000402010386e02c0197e01000402510701600c0900800806287b80b00658409162084011dd780b00604804004030e02c0181200232022059716002c380120020102cb80014600c0400100837d805803024004020440b2e02c01832010004020597
  | 7, 3, 6 => 0xe200c090080021191ab80b006f2409008002011c058030107dc95801008e02e0380302402000804747202c018080021106fb80b006818040010081d1c05d1300604804001008e02d570120100040201e701600c0900800201289385a0c00480400100837dc05b360060481a801008e02c019450240200201870173e0018120102b802380b006d0009008002111c05803024070008040b2e02c0181231e020020187
  | 7, 3, 7 => 0x2c0181217800402300b006dec09008002385e2d00b00604804001042e02c018120105e000c28701600c090080020128b380b02402179804030079c0580302453804047008e02c01812010010081f0701600c090083ee00415380b0060040205984637dc05c6802402000804790e00cb08360240200201876c002c018120020102cb80001600c0914e0820a980580302402000804a2ae00c09008002270025147
  | 7, 3, 8 => 0x1600c090080020128eb80b39c00c09066002011c0580302402000804a38e02e8d8030240200080470160201a80100837c0f380b0c0048040040307c1c058030240202c004020e02c018120100068d004701600ca38120020102cba100161b009008002011c05803a3204804001008e02c0181201000402518701600cb09dd0103c802380ba2e00c09008002011c05803962020008041bee02c01961010004020df7
  | 7, 3, 9 => 0x170400181201000493380b006048040ae0086fdc5800b00613404001088e02cf480302402000829700604804001138011bf380b006048e6008002011c0580302402290001008e02c01812010d3400804701600c09001008fe02cb80b01a0480400100947dc00003024020008045ecc02c018120100040251e701600c008041021646fb80b00604804124008061c2d00303604804001008e02d2d003024834008c87
  | 7, 3, 10 => 0x1600c0900800201291380b00604804001008cfdc0580302420cb3801008e02d0d8030a4020008047006048f900800201006380b00604804042008825c5180b006020008041bee02c0181d010004021b6701600c090080021128a380b00604804001009485c0580302424037004030e02c018120101111c0187006048040580020100f380b0060480435e002011c018120a402002018018e84005c6c024020008047
  | 7, 3, 11 => 0x1600c040510020106fb80b006048040040300e1c2d00b0240200201803ce02d8f01201020000804701600c090080021d1fa380b39c14804001008dc9c0580302400422059822e02c01812010004024f7701600c0916907800402397a00604804058002011c0581229c3b404001054e000000030360f0008045016048768080020106fb80b006048720080020a9dd88030240200080408ce18401812010004020597
  | 7, 3, 12 => 0x16048040ae008060f83c2d01600c090080ac011c0181203a0200089c008e02c018120100100c525701600e9201201000402396a0240200080403c031c058033ba04804001780e02c0181206a0100c059700000c090080b000422300b63c00c09083002011c0000b0063c072001008c02cb08120020102c81e701600c09008a460100c380b006048a700100908dcb50670240200080403ce00005812010200020186
  | 7, 3, 13 => 0x1600c0908501000442380302402000804a50031c058030240d400804858e02c3380302402002018701600c090ed0020102cb86700604804001a4e011c058030100063f0041bee02c01812010004023be700002c0181208a0040233fa01600c09001008165e528ec00604804001008e02c0181201010802018701600c09008002111bf380b00604804001009499c058030240040222e5f4e02c01961024004108597
  | 7, 3, 14 => 0x1600c0900800201296b80b00653819008008061c0580302487c04001008e6f80580302414400804701600ca28080d600402380b00604a96008002011c0580302402000804a56e02c0181206a80000804701600c09008008060063bfa0060480404c002011c0580302402000804a54e00c0900800349c0200c701600c09008a5200402380b006048040040308b9c0580302463c0400108ce02c01860024834008c87
  | 7, 3, 15 => 0x1600c0900800327822380b0060480e035002011c05d0400604804001008e02c0181241a02000c7e7016048040010089e59e380b00604906801082321c058030252c41e001008e02c01d2f0240200080470167a40181201001297380b0068180400100837dc0580302419800804190e02c01812010005ed04472fa00c0900800201006380b00604866001084011c05a6f0240200080468ee02c018120a4114008047
  | 7, 4, 0 => 0xe200c09008098004223803024020008040194c5c5800b0240200080495ee02c6b0120100040201e701600c09008002110f8380001600d0d008002011805b36006004020591bee00c09008002c0c0200c700002c0181b07800402300b0063c004001008079c05803010004220df7c4e02c01a3402402000844701600ca2a340020102cb80b0060480e808002111c0580302402298001008e84005803024588008047
  | 7, 4, 1 => 0x160481a80100816611b80b00651c09035002011c0580302429c040a6008e02cf4812010004e101e70167380185201000402380b00604a85008002011c05803056148008040b2e02c018f002402002018701600c0914e01000559b80b01a04804001008119e9a00b00604804001008e02c0181241a00464308701600c0900800201299b80b00604906801008c21c05d32006020008041bee02c090018fc0102c81e7
  | 7, 4, 2 => 0x64940900800201006380b006048040010094ddc0580302402161804584e02c0181201052c00881701600c0900800260002380b006048208040b3045c0580302402000804a6ce02c01812a6a004020597006048a70080820100638030561480404c002011c3880b00604837001008e02c0181209800402308701600c092830020106438000167100400100837d8058031201ac37001008e168058030240200082a7
  | 7, 4, 3 => 0x1600c090080080400c380b0060480400100943dc058031e00200089c008e02cf48120100040213570060ac0400100837c06380b0065152c808002111c0580328a58404004030e02c01812a7202000804701600c09008400011df39c600604815808002011e9c00b00604804001008e000058081001ac00804601600cee8088380043a380b006048040010082e9c0596a006048a7041008e02c090e40100040201e7
  | 7, 4, 4 => 0x1600ca28120100040238030240209e001138119c0580302402040844030e02c01d3b02402000804701600c49008002010e5b80b00604804001385239c058030100f021004030e000018120102402c010601600c090080082100c380b006048041b2008061c058030101ac00842008e02c01d3a02402000804701600c0903c0031f802380b006048040c8020061c059ce006020008044f4e1ec018120100040213f7
  | 7, 4, 5 => 0x1600c090080020129f38000160cc0900800201180580328a24804001008e02c0181201000515c8e7016048040010090c80f3800016984090080020118058030101ac00804018e00005b510240d400804601600c0920d0020103d380b006048040010094f5c058030101ac6c001008e02c0181229cd9c00804701600c093d001000402380b0060480453c002011c0000b006048008c9190c02c01812608004020747
  | 7, 4, 6 => 0x42002c0181d01000402380b00604848001088165c058120100040201e938e048040010080780634e701673875812010004023871006048a7008002119c05803024130008040f4e00005803024eb002018637c02c7581208a00402380b3d2710090080ac011c05803468004210040b2e02c018120104f0020107016710090080021d008380b00604a9f801008165c090080020102301e018e02c3001203a020008047
  | 7, 4, 7 => 0x1600d000010081646fb80b00604800841008d05cdf00305602000804336e02c01812010006a08047a8002c0181201000402380000604804189002011805803010004020dfa1ae02c09008008061cb01e701600ca2801008320423800006048040010080318058120102700201003ce02dcd0080020106f81e701618009008002010f8380b006020008040f4be9c0580302439000804030e16827803024020008047
  | 7, 4, 8 => 0x160340900800201064380b006004020440b237dc05803024020008047a2e00c090520100040200c70160f80900800201064380b006b1c0400100837dc05c9300604804001008e02c0196102414400804701600c090086ec1100c380b00604a84808002111c058039c004906801190e7a40181201016000804701600c090080020114a3800006248040010080318058030240204801093ce02c01812064004020597
  | 7, 4, 9 => 0xb402c090080020100f38000167140900800201180000b00627404001088c6f80181210c02000804701600ca28080080606fb80b006048008040b28d5c0580302419800804868e02c018120115080080470b402cf48120100100c380001600c09041008ef98e41d700604804001008e0002d0030240202380461ac00c0900800201023380b2d477409035002011c0580302424037001008e02c01812010004222387
  | 7, 4, 10 => 0x160480400115c010f8380b00604906801088165c0580364c27404001008e02cf48120100044081e701600c0900800211104bcd401600c09008002111c0000b0063c004090020d2b8058eb02402000804701600ea201201000402380b00604804001384111c058030240202b379008e0000581201020000804601600c0918f010004c73d4301600c09008002011c0580302402000804070e840018120560204e0047
  | 7, 4, 11 => 0x37c00c158080022b802380b006048040d8002011c058030240200080445ce02c018120100040254773ae7380181201000402380b00604804001009519c058030101ac00804020e02cbd1e90240200088171a600c0900807800402380b00604804545002011c05803024021e6801008e02c01812010004210047016180090080082040c3803024020008044f4031c0000b0240202b00403cca6805a61024020020187
  | 7, 4, 12 => 0x240200080419007806380001600c0900100861d9d880b0060e404001008e001510030240040222e60175280181201000402380b00604872001008205c0597a0240200084403ce02c0181241a1b800804701600c090080021100c380b006048a7041008119c0580302402000804a92e02c0181201062400804701600ca280807800402380b00624804001084011c01836024020008041bee02ea40030242f0008047
  | 7, 4, 13 => 0x1600c090080080618e3803010810008041be031c059e90240200089c102e02c0181241a0100c1ea70165e801c5501000402380b2d404815835002011c05803a9a04804001008e02c018120100100c54c70b402c0181201011c02380b39c00c0914e082011c0000b02406804001008c00c090080023c80200c70167a4018f001000402380ba9600c09008002011c05ca539c14804001008e02c0181229c070008047
  | 7, 4, 14 => 0x1600ca28080020103a380b006048040900084fdc058120100040201eaa0e02c019470245380080470060480408000201006387b2d400c09008002011c0000b4ec0481a801008c0000181201000402391601600c09008a9e00402380b00604804001054ea5c058120102b802081030e00c09008138010230107a9c00c0900800201006380b006048040b7008061c058030240209e001088e0003d8030240204e0046
  | 7, 4, 15 => 0x1600c0900810615802380b00604819035002011c388030242f00080408ce02c0181201154c00804701604934001008078dfb80b00604804552002011c0580302453800c5d008e02e340030240200088170001ec0181201011c02300b2f400ca283c002011c2d06028a04804001008e00c290080780040200c701600c040420080606fb80b0240200089c088079c05d5100604804001008e02c018f0024020008047
  | 7, 5, 0 => 0x1600c0900803200402380b00618009008008061c058033ba04906801190e00c0904c06a0044e00470c200c0914e01000402380001600c0a00800201180580328a58404001008e8400181b024020008047017554018120100040238030240201e058002011c0580302402000804aa8e02c090080020116981e701600c0900800211211b80b0c0048040010088adc0181214e02000804018e0000580328a0f0008446
  | 7, 5, 1 => 0x1600c0914e08201064387b01600c09008138011c01a5902402000804018e02c6d0120100040201e7006148040010081d006380b006048008440b2d05c058030240216f804020e5f4018600240200080470161b25601201000402380b0060201e001084011c0580302402000804108e02c01812010004d9004737c02c018f001000402380b00604804004030d11c05803024020008c8020e02c01812010004020107
  | 7, 5, 2 => 0x1600c0904c0cc00402380b00604804001009561c018120100040200c3c6e00c090080b000402074701755c0181201000402380b006c0809001008165c058030a402000804aace02ca28121da02000804701600c0921801000464380b0060490c008002011c0000b006584040f2008c840058120100100c01e701600c09008002011c8b9e902402000804018d39c058120100040201e584e02c0181241a198008047
  | 7, 5, 3 => 0x1600c090086ec00422380b006048040ae008061c05803010004020ba1bee02c018120100040255c701600c0925c0100100c380b00604804004610061c0006c09e04804001008c02c018120100040255b701600c09008002012ad380bab200c09008008061c058120100040239603ce000058da02402000844601600c091620020116f380b0068680400100885dc0580302402048010030e02c018120980d4008447
  | 7, 5, 4 => 0x1600c090081fa00402380b0060484e808002011c058031e00201e001008e02c6d0120100044e004700002c09008002ef002300b0060480400100957dc05803010010080181bee02c018120100109fbf4714600c09008002011ed380b006f1009008002011c2d06002402000842008e0000596a0240d40201860060480400101e01006380b00604aaf008002011eae80b00604804001008e000300120980d4008046
  | 7, 5, 5 => 0x2c093ef06a00402300302402000804998031c0580302402000804ac4e0000597a02402057044600002c0181278200402300b00604804376008c71c05803ac204804001008e02c0181201015802046701600cb080800210802380b0065f804001008061c05803024020480c9008e1c4090080020100f00c70161b0090080081180c386700604804001009331c05d6000604804001008eec405803024004020597
  | 7, 5, 6 => 0xc0400100837c06300b00604804453002011c05803024020020180f4e02cf48120a40202b0047017590018120100100c380b39c00c09008002499c0580328a0f000804510e02c0681201024000804701600c093a82c4004023a9a01698409008002011c3d8030240200080408ce0000580d02400402059601600c09008002012b1b8032c20d80400100837dc05803024e68008040b2e02c6d012010004238047
  | 7, 5, 7 => 0x161800904c06a00402380b00604804090102041c059e900715404001008e02c018120020102c935701600c09008002012b2b80001600c04001008fd580586c09e04804001008ea68018120100040200c701600c780080020103a380b0067742603c002011c0597a3d204804001088e02c01812010d9c0084470060480400100841806380b00696404001088959d0800b00604804001054e180090080020102301e7
  | 7, 5, 8 => 0x1600c09008002012b4380340c14804001008031c05803024022b3804030e02ca70ed0640200080470165a83601201000402387100604804047008031c0580302439000804088e02c01812010b7c00844701600c090080020112b3b930e200c09008002011d4c00b0060480e001008e02c01812acc02000804701600c4806e0020106fb80b00602035801082011c018da0240200080408ce5e9488120100040200c7
  | 7, 5, 9 => 0x167a4018870100100c3a39006048040010888e1c0580302402000d69008f2740580302402000804701600c090080020118e380001600cb080801e01197c80b00604804001008e02c018125e60100c05970240200080417e07806380b00658478008002011c0580301024035801020e02c018120100042248e701600c0920d002010f5385a0e200c09008002119c0580302402000804716e02c0181294c020648047
  | 7, 5, 10 => 0x1600cbf00800201040b94f0c200c09008002011c001be00602000804336c00c0400100837d3d00c70b4180090080020100838000240040205903c031805803ad604804001008e02c018120105e002018772600c090080022d802380b0060d4008040b237dc05803024020008047d2e02cb5012010004020917000a4409008002011a7300b006ac809008002111c058eb02402048001008e02c018120100040256a7
  | 7, 5, 11 => 0x16048040010087500f380b00604804056008321c058032c202021004088e02c0189d0100f000804701600c090010881657d387b00604804001020111c0580302463c1e001008e02cbd00310e0200080470167382900806a00402380b0ce00c0400100837dc05b5500604804001008e6f8058120100042201e7006048040010e804006385a0c004804001364011c090081200040201e018e02c01808002108020df7
  | 7, 5, 12 => 0x1600c0900840000422380bada00c09008002011cb500302400402059018e02cf48da0240200080470063d0090080022b802385a01600c09004030165c002100060480409c008c02c0182b0980f000804701600cee80800201210b80b0060200084403037dc05803024021bb0ae008e02eb60032fc020008047016048ec0080020100f380b00604804001008499c0580328b02804001008e02c018120101100c0597
  | 7, 5, 13 => 0x1618009008002012473d6f01600c09008002111c2d00b0060c804001008e02c018f0010004020df701600c09008002010ecb80b024020e00010086fdc0920d0100040201e018e840058120100040201e7016a4409008002011a7380b00604804373002011c058121da02000804020e02c018127340d400804701600c0914e41a0042238600240ac04035002011c059e90240201e001102e02c018080020106fd6e7
  | 7, 5, 14 => 0x1600c090080035c802380001600c092000090458058030247dc008040b2e000519e902402000881665602c0181201015802380b00604804001ae2011c0580302439048004020ed8005803024020008447ae002c0181201000402380b00604900804030165c0597a3d2048040ae008e02ce20120100040249e701600c0900812000408380b8f600c09008002011c058120100f00084403ce02c090080020114c81e7
  | 7, 5, 15 => 0x161b00900800201023380b0060481e0010088b9c05803010004020841bee02c0181201001212ac270171a03001201000402380b00604804001732011d0800b0060480409c008e02c0189201000457004701600c1580800201210b80b0060200080402037dc059e9024020008810e8e02c01947024020008447016dec0681201000402380b024021b380115c011c0000b2d40481a801008c28c01812010004020187
  | 7, 6, 0 => 0x1600c090080020103d380b0060480080f008321c059ce024148008040b2e02c01a18010004020df70b400c090080030fc02380b024020008ae009239c05803010104020181bee8400580302402023804701600cee8120100100c380b02402000874088079c0000b3883c004001008c358018120101300080470e200c6d01201000423380b8d004804001008d11c05ca500604804001088e02c018120100062e8447
  | 7, 6, 1 => 0x1604804001aea0100f380b00604804574002011dfd00b00604804001088f3e0018120100040200c701600c0924e0100040239be01617409008002011c05803024021d8001008e02c01812010006b9804701600c0406b0dc0040238710164b409008002011c058030240201a844030e02c018120101980201871607a40181209800402380b00658404001008959c058120a40200080437ee02d7b9dd024020008047
  | 7, 6, 2 => 0x1600cb08080840102cb97d01600c09008002355c058da0240201e001008e02c019450245380082a70b402cf48080020106fb80b00604804001ace011c05803024004024320b2e02c0181225402000804701600c09008002012bc380b006048040010095ddc05803010474008ae008e02c0181229c13020804701600ebb01201000402380b44814804035002011cb50670060481a801008e02c0181205a020008047
  | 7, 6, 3 => 0x161b00900800201064387101600c09008002881c0580302413000804054e02c0181260800421004701600c0902b0100100c380b00604804069002011c05803024020bc001190e02c01812010a0c02018701600c0920d00201015380b006c080914e002011c0183602402000842008e02c01d7902402000804701600c090010081664e380302400402059018d39c0580301000402074336e02c01812002bcc020597
  | 7, 6, 4 => 0x175f0018080020106fb80b4b400c0400100837dc05803010004022561bee1c4018120100100c299701600c09008002012bdb85a01600c09001008165c05803196020008040e8e168058030255e8008047016738018122c400402380001600c090880020118058033ba0201e004030e02c01812010004021a3701600e5306f01000402380001600c092b50020118df0b000604826001008e94c018120100040231c7
  | 7, 6, 5 => 0x54400c09008002011e73a9100604804001008b09c058032c232c04001008e02c0181201000402581701600c0900812015802380b38800c09008008061c0000b01a048a7001008c02c018120101b800804701600ddc0120020102cb80b00604804001009601c0000b0060482b0040b2c02c01d7f02402002018701600c09008002012bf380b57e00c09008002011c002100060480400484ac02c01d7d024020008047
  | 7, 6, 6 => 0x1600d5701229c00402380b00604804001009615c000710d804804001008c1c401bdd024020008047006514b083601000402380b006e14040010086fdc5180b1b404804001008e00c090010083202c80c701600c09008002012c2380003604804001008079805812010004020dc03ce02c01812010040223f4701600c09001008166c1b80b00604906801191291c05803b04020008041bee02c018120021102c81e7
  | 7, 6, 7 => 0x1600c0903201000422380b006048b1001008321d0c8030c004804001008e02c018120100052b3f470173640188701000402380b00604982001008041c058030560201e004030e02c019dd4b202000844701600c0958601000402385a01604804001008f21c058032c2048040011c2e02c01860010004020df700002c0181200201171b00b4d404804035002011c0000b006048040011aac02cbd161024020570047
  | 7, 6, 8 => 0x1600c091f20100100c380b00604804090020165ec400b00604804001008e02c01ce001000402074716002c018120101100c380b00604804001052041c05812010004223c803ce840058080020106f81e70060480404c00227022380b0060200084100837dc058037340d4008041bee02c019dd02402000804701600c090011381102cb80b0060480400100961dc0000b00602000804386c02c0194e06a004020df7
  | 7, 6, 9 => 0x1600c09008002012c53a1001600c0409c00837dc0580302429d06801008e048042c30020100f00c701600c290080020115538710161b009008002011c058030240200080487ce0000580313a2f000804601600c04001008c206fb80b00604804066002011c5180302402000804698e00c0900800201006514701600c09008002012c4b80b006048a7008088061c019450240202c001008e02c018cb010004020df7
  | 7, 6, 10 => 0x6048480580dc00402380b0060480080472c165c058030249a00080403ce02c01812b1c020008047006048040010088ad7b380b00763409008002011c058030240100c2990b2e00c09008002011bf00c701600c090a709800402380b00696415808002111c0000b02402000804636c02c0197e01000402059701600c0900100816561380b006048008040b3631c058034a204804001008e02c01812b16020008447
  | 7, 6, 11 => 0x6048040010092780638030240213b801008079c0000b00604833001088c000090080b02000080460167a40900869a00440b80b00607404001008321c01812010004023da018e02c018080020103d0df701600c0914e4020100c380b006048008040b26d9c058120100040213f03ce168059e9024020008297b1e02c0181201000402380b00604815808002011cbe80b00604804004030e02c01812178004020187
  | 7, 6, 12 => 0x1600c0900800364802380b0060480409c0084fdc05803afe04804001008e0000580314e0202100460e202c018128dc00402380b00604877008002011c05d9100604804001008e02c0196102410802059701600c090010080405f380b0067740403c002011c0580302402000804b20e84038803024020008047016048041c000270802380302407404001008031c0580328a0480080477ce02c018127fc020008047
  | 7, 6, 13 => 0x176580181201000402380b006774040010081d1c0004f0240200080403cc840018120100061f80470167a4090080020106e380303604804001008119c05803025070008040b2e02c01d9502402000804701600c09008002012ca380b006020bc00100837dc3880b006048b1001008e02c018120100040259370165e8090083800100f380b006048041c0008061c0586c02402048001008e02c01ce0010004020df7
  | 7, 6, 14 => 0x1600c49008002012cc380b63c00c09008002011c05abf006020008041bee02c01812010004023a27016710090080ac01008380b02421404001008079c2d00b006004020591bee02c01812010004025977016048040800020118db80b0060200080434637dc0181201001040818018e0000580341a004640df601600c090082ce00402380b006020008440b237dc0017a09e04804001008c02c01812010010150187
  | 7, 6, 15 => 0x6048040010088e006380001600db500800201180580302453804001088e02c018080021d06fb10701600c091d80020102cb80b006048f9008002011cdf00b33e04804001008e2c00580302402000844701600ca289d01000402380b00604804001009665c0580302402000804128e1ece20120100040201070060484800100816406380001600e21808008fe180000b1b40485e001008c00005803024020020186
  | 7, 7, 0 => 0x2c0900808e0100f300b00698409008008061c059e928a04804001102e00c090080027080200c701604804001008118c1b80b006048043b9002011c0000313a02000804018c02c018120785e000804714600c090080020102cb80b00602000842008211d7580b024020008046fce0000580d02402000844601600c0900840800402380b0060480459b002011c058030240209e09c020e02c01812b34020008047
  | 7, 7, 1 => 0x2fa02c0181201000402380b0060496e001088959c059e910e0201a801008e02c018120020102c94870f600c090080020104db80b006048a70010820a9d0c80b0e004804001008e02c0181207800422059701600cee8080020106fb80b0060480400108c0a9c05803024020008a6008e02c018084080106fa09716000c092c709800402380b4c204804001008061c0594501a04800804190e02c01d9c024020008047
  | 7, 7, 2 => 0x1600cbf0120020102cb80b006514a7032002011c058030240043a0440b2e00c3001201000402514701600c090081000100c380b0060480459e008061c000120100042201e018c02d0d8120100040201e701600c0904c002011b8385a0060480409c008061c058031e002000804020e02c01d9d02402000804701600c090081e40100c380b006048b120d002011ec400b006020008041bee000f48120100044080c6
  | 7, 7, 3 => 0x1600c8380812000402380b006048045a1002111c058030241b8008040e8e02c0196102400422059701600c0914e01024008380001600c0400189e01182d00b00604804044030e13c0181201000402046701600c090a70100100c38b001600c09008120041c090080022700201e018e02c0900810000402018701600c0914e01010402380bb4000c09008002011c0000b006048042f372cc02c0181201167c008047
  | 7, 7, 4 => 0x2c0181201000400300b006020480010091f5d080030240204e004a28e02c01c0a3ba02000804701600c090bc00201022380b0240200084403c031c000030240202380408cc02c01812010004150c87b4602c0181201000402380b0060218180403037dc0580302402000804054e02c09008002012d101e701600c090085e601008380b38804804090008041c00003024020008045e2c000019450780040200c6
  | 7, 7, 5 => 0x1600c0900800201178baeb01604804001384011c0580302453804001450f69005803024020008047016cd80905201000402380b0060480400f008061c0580328a0f000842008e02c01961010fb400804700002c018120100418e300b0060483303c002011c058120560040205903ce02ca78030240200084470160480414b10000402380001600c0914e0821118df00b0241140080403ce00005803024020008046
  | 7, 7, 6 => 0x1600c0914e0100052db80b3d204804001008d1dc0000b006020020181bec840018120102700249e701600c040016060103a385a01600c090e4002011c05803024a0c1e001008e02c019450240200a804701600c0900808e01023380b3d204804001102041cbe85a0c004804001008e02c01961024020022de701600ca281243000402385a01618009008008061c05c931b404804001008e02c01945024020008e17
  | 7, 7, 7 => 0x1600c090080023c802380b2d400c09367002011c01812010004022c294ee00c1b01201019800804701600c043ed0020106fb80b02486004001088079c0580302402000af3088e02c019610100058180472f47a40900800201006380001600c0411d00201180586c024021ae801008e02c01812010004021e1701600c0950900201064380001600c0900100807d80580302402002106030e02c01898024020008047
  | 7, 7, 8 => 0x1600c0900800201145b9d73d200c09008002011cdf00b1d604804001008e02cbd0120102b80200c701600c7800800210402380b006ab80941c002011c0580328a0f000804108ee6c058eb02402000804701600c09008088061cb380b00604804001008f85c2d00b006020008043b4e02c01b9a010004220df701600c0900800208464380b00686804001008111c018120100042200c69ce02c018601e0020008047
  | 7, 7, 9 => 0x8d000c0900800201006380b02453876808082011c3880302402002046030e00c09008002011a600c70f600c090080020100f38034b2a2409008002111c058120100042b00403ce02c01812b5002000804701600c040010840103d380b00604853808002011c0580d0240201e001008e02c0181214e02000800701600c09008b4e00422380b006048045a6002111c0580302402000da5008e02c068120100040206d7
  | 7, 7, 10 => 0x1600c09008002010f1b80b006074040010080a5c0580302458804004030e02c460120100040201e701600c040900020102bb80b3d204804001008d39c05803024022d4801008e0003d80302402000844601600c040016060106fb80b1b404804001008041c0580302439004090020e0002d0600240200080460f602c018121c800402380001600c090080ac11191c80b00604804004030ecac058120100040201e7
  | 7, 7, 11 => 0x6048040018ba01006380b006048040040316adc090080022b80200c69ce02cf4860024020008817016048290ed01000402380b0060200080405437dc3880b0240200080403cf6a80580302402002018700094c0181201000402300b02402040001008111c3d80302402000847008ed80018120100040200c701600c0900800203c0238120100f00080403c031c058030100f0008f2008e02c0900815c0100801e7
  | 7, 7, 12 => 0x2c204804001008078063a100060480413c138011c05803024020025ac030e02ce70080020106f81e74fc02c0181201000402387101600c04001009119c058030240200080446ced80058120102000080470b402c0181201024008380b00651409001008c21c0580347a0200089c008ebac0580302402000804701600c040011e40103a380b0065f80914e002011d080030240204e004030f294018120100040200c7
  | 7, 7, 13 => 0x1600c0403c00203c02380b2f400c0900815c111c058030240200084436ce000360120100044e0046006f740900800227002380b00604804001088e59c0580302402000bbc008e94c0580302402000804711800c090080020102338030243b404001008031c0580d024020008041bee0000580307800402288642002c018120101100c380b2f4a4409008002011c05cf800604804004030e02c0181229c1066c0047
  | 7, 7, 14 => 0xb400c040011380106fb812010004020df03c031c000a30060487d001008c8e40580302402000804700002c360120100042230000e200c090080024198058032c204804042088e8640580302402000804701600cb08660020106fb80b006048040010096b5c3d9e900604804001008e02c0194e06400420804701600c09008008060dfb80b0060d809008008061c0586c0240200080403ce02c090081200040201e7
  | 7, 7, 15 => 0x1600c09008002f0022380b0076bc09008002011c0580307800421041008e02c090520100d400804701600c090080031f808380b0065141e0010081e9c2d00b006020008441bee02c09008b5c0040201e701600cb080800203c02380302402000c3f008119cbea100c004804001008e02c018120110c00080470161b009008002270023a9100604804001088031c058030240220e001088e02c018128dc020008047
  | 7, 8, 0 => 0x16dec090080020100f380b006048020180b3045c05cf800604804001008e02c01812010004023e2701600c0400101e0106fb80b006048040010096b1c018120100040200c46ae02c018120100053e804701600c0900807815802380b28a03409008008061c0580302407000804190e02c0181243000420804701600c09008002012d5b80b006514090040307a9c05803024834008c8030f6a805803024020008047
  | 7, 8, 1 => 0x1600c092dc01000402380001600c0e80800211180580302407404004030e02c0196201000402074701600c09008008f680c380b00604a2f808002011c059e90d804804001008f6c00580302402000804700000c0e80800227002300b00604900001009045c058030240040205969ce02c018120100100c37e701600c090082dc0111ab80b00604804001850111c058030240200084436ae02c019620100f0008047
  | 7, 8, 2 => 0xb6402c018120100100c380b0060480413f088061c058030240202b004220e00005803024b7000844601600d5701201000619380b006ac8040010089e5c0580302419800842008f0640580302402000844742002c0181201024008380001600c090010082f980580301000402421412e02c0181241a02000a17701600c090080036c402380b00604800810088165db02100060480409c008e02c01812010108023597
  | 7, 8, 3 => 0x1600c09008002011bf380b00602000bc008837dc05812010004021354f4e02c018120102700209b701600c0900100816608b80b18800c09008002011c0181b0240200080403ce00c090085860100800c701600c0900108201184380b00604a84808008061c0181201000402425532e02c360120100f00080470160480400100826c0f385a9f018009008002011c0000b0c007404001008c00001812010d744e0046
  | 7, 8, 4 => 0x1600c6d81201000402387b01671009008002011c058030245881e001008e02c01961010108022de701600c0901d010004023800016048040440300798058030240200080493ce02c01812010004025b5701600e5303201000402380b0060c906808002011c0000b0060216f842008c00d120c602402000804701600c090080036d002380b0076cc0400100837dc05aae06604804001008e02c01812402020021ea7
  | 7, 8, 5 => 0x1600ca283c00229802380b006048042f3030e59c05803024104020183d4e02c0181d0100f00080470160340900800201008380b0060480400127e111c05a6f00604804044030e02c0181201001040818701600c0400108401010b80b00604800841088165c058030245e000841190e02c0186002400422059701600c0900116c0102cb80b00604804001174041c05ac400604804001008e02cb500306a004020df7
  | 7, 8, 6 => 0x1600c0900827800402380b006048040900204fdc05803024020008c9088e02c01812b7202000804700000c0904c002011e7300b00604804001008061c0000b3d204804001102c048040010080400f00c70167a4090080080600f3db801600c09008002011c2d06002407404001008e02c01808002012db8df70160480414b00201040b80b00604804001008825c0580302402000844b6ce02c01b3e240020008047
  | 7, 8, 7 => 0x1600c092010083200c380b436048040b7002011c2d06002402000804030e02c018080020106fc7d701600c090086ec00402380001600c090830ac01180580302402000af372ce000058da0240200080462f400c0900800211006380b006048040c8088061edd80302402000804018e02c018120100044201070f600c090080080400c380b006ab809001008321c0000b006049e6801008c02c01812010006dd0047
  | 7, 8, 8 => 0x1600ca283c00203c0238000d80480400100803183897a0060480400108ce5e8090080022b80200c701600c090080ac01008380b006048b1042008061c058030240205700468ee00c090080080614c80c7016048490080020100f380b0065145383c002011c0580302402000810638e02c018120100f00082a701600d2c8080020112b380b00604804004030fd9c300120100040201e018e02c018f00100043a0107
  | 7, 8, 9 => 0x1600c040900d600422380b0d804804001008041c0580302402000804b7ce02c018120105e000810701600c090081203200838710163680900808e011dfd00b00604804001008e02c0181201066800804701600c09008002011fb3b2b01600c09008002111c058032fc53800841008e02c01801008165a08df701600c09008002012deb80b00602000b031bec41c0580302402048044030f6f005803024020008047
  | 7, 8, 10 => 0x1600c095c001000402380b00604804090002111c518030240200080408ce02c01a3401000421004701600c97808002011df380b006022df80100837dc058030246c404001088e02c01812010010083f470f600c090080022b8023a1000618009008008061c058030240229a801008e02c01812010dd800bf4701600c09008120dd822380b006049069f7002011c05803024022bd001008e16830012010004020447
  | 7, 8, 11 => 0x604804001b8601006380b006020008040b237dc059e9024020008817b4e02c01a5902400422059701600c0900800370802380b006dec09008002111c0580365404804001008e000090080080600f00c601600c09008b8200402380b00604804001088fd1c0580355c04804004030eab00580302402000804753402c018120100114cb80b00604906808002111c058032c4004210040e8e02ce2049024020008047
  | 7, 8, 12 => 0x1600c09008b4200402380001600c090081204fd82d00b00604804004030e02d62012010004022c270b402c0181d03800402380b006048a7008400011c000120100040201e018c02c01812010bcc64018701600c090080090c80c380b006514042df002011c0000b0061b8008041bec0003001201000402029600002c0681201000402300b006048041c0008d1dc0000b0060480413c020c02c01812010005888047
  | 7, 8, 13 => 0x1600c0900800201169b8030240221f804030031c2d14f0c004804001008e000058eb010004020df600002c0181201015802300b006048040040306d9c05803b8a04804001008e02c01dc402402002018701600c0900800201c02380b0076bc0906e002011c019ac28a04804001008e02c01812010004021a6701600c040015ca1040238030240200080468e031c058120100051584403ce02c018010081646fa887
  | 7, 8, 14 => 0x1600cb08010840102cb80b006514008040b237dc058030240201e090020e02c01812010004025c770b41c4f481201000402380b006048040010086d5c05803024022e3001008e02c0181241a004648c870160480400100807975380b0060490083c008061c0580302402000815008e02c0181201024000af3700002c019450cc00402305a0e204804001008079c058030240200080472ce02c018120100f0220187
  | 7, 8, 15 => 0x1600c0900816c0100c380b00604804044030c71c05803024020d9004020e02c0181201015802018701600c090080201100c380b00658404001008b79ee400b00604804001008e02c01812010004025b6700002c0194514e00402300b006048040010084fdc0000b00604804004150c0002d06003a02000804601600dbd81201003c023a100e200c0900808e011c05803010004023c01bee710090080020100800c7
  | 7, 9, 0 => 0x1600d5703c00201180000b00604804044030c02c01812010004025ca701600c090081200418e380b00604804090002011c058030246c404001008e02c0196102402079004701600c3001201000422380b006048045c9002011d9580b00604804001008e02c018120100100c0bf7
  | 8, 0, 0 => 0x2c018080020106fc21701600ca281201000420804801600c09008002010408c88000000058032fc02000804601600c0900812016000804800002c018120100103a018701600c0902b010004020df801600c301450240200080480165a80181201000402044800002c01a3402400402059742002c0181229c02000804800002c01812010004022887000000058030240204801060165a8018120100040242c81608400580302402000804800002c300120a4020008047
  | 8, 0, 1 => 0xe202c0181201000402018800002c018122c8020008047000e6c0580302402000804700081c05803010004020df700002c0181212402000804700000c090080021040200c701600ca2812010004570048017294b50030240200080480167a4018120a40200080480001c40580313a02000804700002c01a5902402000844700002c0196102402002018701600c0900807800453004800000c300120100040200c700002cf480302402000804700002c09052010004570047
  | 8, 0, 2 => 0x5803010004220df601600c090080021040200c80b402c01812010004021b6800002c018120100100c0df700002cbd003010004020df701600c0900800210820804837c02c018120a402000804800002c0181201000402310700002c018080020106f81e701600c300120100040200c800002c018120100040242570006f80580302402000804701600c090080022b892004800000c090080022b80200c701600c300120100042100485d602c018120100040201e8
  | 8, 0, 3 => 0x1c4058da02402000804701600c3001201000402010801600c090520100f000804800002c018120105a400804701600c090081200040201880e202c0181201000402081800002c018120020100c059700002c018120100f00080470165a80181201000402059801600c09008408004020df801600c090080022b80200c800002c01808002270020df700002c0181201000422217700002e6c80302402000804700002c018120100066c004701600c09008002010230448
  | 8, 0, 4 => 0x28c0580302402000804701600c0900812000402081801600c0900809800402018801600c090080022b802010800002c0900806a0040201e7017388b500302402000804800002c0181296202000804701600c0900800201064044801600c0920d01000402018800002c018120020102cc23701600c09008002c0c020df801600c0905201000402074800002c0181267c0200080470008e40580302402000844701600c0900800210402010800002c01812010004020747
  | 8, 0, 5 => 0x93a02c018120100042080480006f805803010004020df70001680580303a02000804701600cb081201000402021801600c0900809800402081800002c01a0602402000804700002c0181229c0200082a700002c01812010004020df701600c0920d0100040208180167380181201000402059800002c018120100063f004701600c090a70100f000804800002c01812002104020c8700002cf4803010004020df70165a8018120100d400804801600ca29dd024020008048
  | 8, 0, 6 => 0x1600c3001201000457004800002cf48120100d400804701600c300121960200080480002c0058120100040201e700002c01812010004023c8793e1c4058030240200080486c01c40580302402000804801600c0900800201064059801600cee8120100040200c80e202c0181201000402044801600cee81201000421004801600c090080020106fa7a8000000059c402402000804600002c018080020106fb10701600c090080020100f1bf801600ca2812056020008048
  | 8, 0, 7 => 0x1600c090080020100f37e801600c0920d01000402044800002c01812010d3400804700002c01961010004020df7000000058030242f00080466c002c018120102400080480165a80181229c02000804800002c0194502402002018701600c090080020102cc11801600cee81201000402010800002c018080020103a0df716002cb500302402000804800002c0181200201022059700002c0181258e02000804700002c0181240000402059701600c0902b010004210048
  | 8, 0, 8 => 0x1600c0914e0100040204680167100181201000402010816002c0181201000402046801600c09008002104021a3801600d120120100d400804800002c018120100100c00c701600c090082f000420804800002c01812010004023be70000000580302411400804601600c0930c0100040200c801600c09008002010223f4800002c0181201010802018793e02c0181241a02000804801600c0902b0100040201080e202c0181201000402059816002c018120100059b8048
  | 8, 0, 9 => 0x16002c01812010004020c8801600cee81201000420804801600c0920d01000402059800002c019450240200080470e202c018120100d400804801600c301dd02402000804800002c018120100100801870e202c0181201000402235800002c01812010004020ba701600c090080021085300480167380181229c02000804801600c0900812000402059800002ce70030a402000804701600c090080022700249e801600e2181201000402018816002ce7003024020008048
  | 8, 0, 10 => 0x1600cb083602402000804801600c090080020100c01e801600c0900806a2400080480000000581201020000804600002c01812010004020387000168058120100040201e701600c0902b0100040219b800002c018121201b800804700002c0181201000422238701600c0905201000492004801600cee81201000457004800000c090520100040200c701600c0914e010004020c8816002c0181209a02000804876202c01812010004020c88000000018120100040200c6
  | 8, 0, 11 => 0x2c0186002402002018700002c019452c202000804701600c090080020104081e801600c090082780044e004801600c090080980d400804800002c018f002402000804700002c0194501000402074701600c0920d0100d400804801600c0902b01000457004801600c090520100040200c80b402cb500302402000804801600c0902b19602000804800002c0181201000422018700002c019450100f000804700002c018120100040222e700002c01812010004210047
  | 8, 0, 12 => 0x1600c0914e01024000804800002c0196101000421004716002c0181201024000804800002c0181213a02000804700002c01812010dd800844700002c018120102b802018701600c0900800227002081800002c0181243002000804701600ca281201000407804801600ceeaab02402000804800002c0180807800421004700002c0181201000402084700002c01812010004d9004700002c018120100046401070e202c0181229c02000804800002c01812010004020107
  | 8, 0, 13 => 0x1600c0900800227002044837c02c0181201000402081800002c0181201024000810765616805803024020008048000840058120100040201e701600c0900807800402018801600d5701241a020008048000001080030240204e004601600c090080020102201e80167a40181201000402081800002c01808002108020df701600c0914e41a0200080480012740580302402000804700002c018120100040231c700002c01812010004022567000000018080020106f80c6
  | 8, 0, 14 => 0xb402c018120102400080480001680580302400402059700002c01812010004021a3700002c0181205602002018701600c090080020102c81e801600c093940100d40080480b41c40580302402000804800002c018120100040207a701600c0916201000421004800002c019dd02402002018700002c3601201000402046742002cb5003024020008048000840058030240204e004700002c01808002010080df70000000596a0240d400804601600dbd81229c020008048
  | 8, 0, 15 => 0x42002c01c7502402000804800002c019dd0100040207477f402c018120100f000804800002c019dd0100f00080470008403880302402000804701600cee81201000479004800002c0181205602000804701600c0900807800402044800002c0181201019800804700002c01808002104020df700002c019dd02402000804700002c01860010004020df70b402c0181241a0200080480e202c018da02402000804800002c018120101b800804701600c09008002270020598
  | 8, 1, 0 => 0x5f40580302402000804701600cb081201000402059800002c019dd010004020df700002c0181201000453004742002c0181201024000804837c02c018120100d400804801600c090080020100849e801600ca281201000402018801600c0914e0100044e004800002c0181201081000804700002c0181229c02000844700002c018123e40200080470002c0058030240200084470173e0018600240200080480000000580302402002018600002d8f003024020008047
  | 8, 1, 1 => 0xb402c018120100040201e800002c01812010004790047000000058030100100c0df601600c0900800201008018801600c090080020104080c801600c090080021080208180000000580302402000804600002c018120100040202a701600c090080020102c8df801600ca281201000402081800002c0181229c02020804742002c0181241a02000804801600e691dd02402000804801600c09008002010223c8800002c018f001000402010701600c0920d010004021d48
  | 8, 1, 2 => 0x1600c090080021080204480001c4058120100040201e700002c018120100040780470172940194502402000804801600cb081229c02000804801600c0914e01000402074800002c01808002c0c020df70b402c018120100044e004816002c018120100040207480000002d06002402000804601600ca281201000402044800002c0181214e02000804700002c018120100040228b701600c0914e0100f00080480006f8058eb02402000804716002c018120100f0008048
  | 8, 1, 3 => 0xb402c0196102402000804801600c0900800201008059800002e7c00302402000804700002c01812010004023e2701600c0900800201022256842002cbd00302402000804842002c018120100040201e800002c090520100d400804701600c090080022b802081801600c092180100040204480008e4058030240200080470008640580302402000804701600c090080020102318e801600c3001201000402081800002c090081200040201e7000bac05803024020008047
  | 8, 1, 4 => 0x1600ca281201000402432800002c0181201000402209701600c0914e01000402010816002c0181201000402010800002c0181201001040818700002c0181203a02000804700002c018120100040249e701600c3001201000402059800002c018120100040237e701600d5714502402000804800002c018120020102cc11742002cf480302402000804801600c09008120004020c8801600c090080022b8022ed80b402c01812010004020df842002c018120100044e0048
  | 8, 1, 5 => 0x2c0181201024000844701600c090080022705b00480b402c01860024020008048000fe80580302402000804772602c0181201000457004801600c09008002270020c8801600c0902b0100d40080480b402c0181201000402010801600cee8120100d400804800002c01812010dd8008047000000058da02402000804601600c3001229c0200080480b402c0194502402000804800002c018120104f000804700002c01812010004020187000000059e9024020008816
  | 8, 1, 6 => 0x2c0181201000402396701600c09008002010220188000000058030240202b004601600c090080020100813f800016805803024020020187000000090080020100f00c601600c0900807824000804842002c0181201000457004801600c090080021040242880000000580d02402000804642002c0186002402000804800002c018080020102c8df701600ca281b02402000804801600c090080020103a0c8800002c01812010004223f4700002c0181241a020008447
  | 8, 1, 7 => 0x580302402022018601600c300120100f000804800002c0181201024000804700002c01860024020008447000cac0580302402000804700002c018120100040213f701600c30012010004020bf801600c090081200040231c801600c300120100045b004801600c0900812000402010801600c090080780044e004801600c090086ec0040204480167a4018120100040201e8
  | 9, 0, 0 => 0xb00604804090002011c0580302402000804030e0000580302402000804600002c018120100100c300b00604815808002011c058033ba04804001008e02c0181201000402010701600c090080021080238000060480400100803180580328a04804001008e02c01812010004020df701600c090080020103a380b0060480403c002011cdf00b00604804001008e02cf4803024020008047
  | 10, 0, 0 => 0x5803024020008046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 48
  | 5 => 59
  | 6 => 70
  | 7 => 81
  | 8 => 92
  | 9 => 81
  | 10 => 70
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 11 0) :: stateWires n (ids >>> 11)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9bfdbbedde7ffc8fe47f2180e74e5e72f3cc7636efb77ffffff9107ffc80ffffffc881009bfdbbedde7f7636efb77fff
  | 0, 1 => 0x9bcdba6dd27cfc8f447f2180ffc9107ff080000000377effffffffc88100ffc9107ff080fc8fe47f23f0e74e5e72f3cc
  | 0, 2 => 0xffc9107aa080e40e444001009bfdbbedde7ffc8fe47f21809bcdba6d8270fc8fe47f23f0fffffffffd801234aba55e7f
  | 0, 3 => 0x18b1a18d0e7f0006ef80037ffc8fe47f2180e74e5e72f180ffcffe488100fff9107ffc80ffffffffffff640244122180
  | 0, 4 => 0xe7481072a080fc8fe47a2180e74e5e40810089c91048827fffcffe488100ffc9107ff0807636efb77fff89c910488000
  | 0, 5 => 0xffcffe488100640244122180fc8fe47f23f0ffc9107fa080fc8fe44801007636efb77fff7636efb77d80fc8f44480100
  | 0, 6 => 0xffff5e7af3ccffffffc88100e7481072f0800370bb80dc3ffff9107ffc80fc8fe47f23f0ffc910488000e40e44722180
  | 0, 7 => 0xfff9107af080ffffffc88100e40e447223c0ffcffe7fa3f0fc8fe4480100fc8fe47a23c018b1a1bf7eff
  | 0, 8 => 0x9bfdbbedde7f7636ef800100e74e5e72a3c089c910488000f77efff7ffff988da06d0270834c1a60d24c0006ef80037f
  | 0, 9 => 0xffffffc88100fff9107ffc80fc8fe47a23c0e74e5e408100fc8fe47f2180e74e5e72f3c0fffdbbc88000fffffffffd80
  | 0, 10 => 0x3701b80dc0f9bfdbbedde7fffc9107ff08018b1ab8d0c3fffffffc8810ffc89007f2080e74e5472f3c00006ef80037f
  | 0, 11 => 0x3701b85de7f640244122180fff9107ffc8067725f92fd8ffffff4488100fffffffffd8018b1a18d0c33ffffffc88100
  | 0, 12 => 0xffff5e488100e74e5e72f3ccfc8fe45a2180e74e5e52a180fff9107ffc80efcf5e488100fffff4488100fff910488000
  | 0, 13 => 0xfc8fe47f23f0e74e5e72f3cc0036ef800f7ffffffffffd80fc8fe47f23f0ffff5e488100e74e5e72f180ffffffdaa180
  | 0, 14 => 0x3001b77efffebfefc801009bfdbbedde7f7406e43723f0fffb5448810089cfffc8837ffffffffffffffff9107af080
  | 0, 15 => 0xfebfefff7fffffcf547ff3c0fffff47ffd801234aba55e7fffffffeddf7f1bf1bb8ddc3f03701b80d00ce74e5e72a180
  | 1, 0 => 0xfc8fe47f23f0ffffffc88100f63eeff77fff6406443223c0e74e5e72f3cc9bfdbbedde7f763000377c80fff9107ffc80
  | 1, 1 => 0xffffffc88100fc8fe47a23c0ffcffe7ff3ccffffffffffff03701b80de7fffff5e7fffc06e874e3a73cce74e5e72f3cc
  | 1, 2 => 0xfff91048827fe74e5e72f3ffffc9107af08089cb54488100ffcffe7ff3fcfc8f447f23c018b7ef8d0f7fffffffffffff
  | 1, 3 => 0xfc8f447a23c0e74e5e72f3ccfc8fe47f23f09bfdbbc880007636efa55f7fec8f447a23c0ffcffe7ff3fcfff9107aa080
  | 1, 4 => 0xffffffffffff800c006002400000a1b77eff03701bb7a2f0fffffffffd80ffcffe488100edcb545aa180edcb54488100
  | 1, 5 => 0xe74e544081009bf9106ddc009bfdbbedde7f763000377c809bfdbbc88000fc8fe448510cfffb547ffd80640244122180
  | 1, 6 => 0xe408007220809bf910488000fc8f447f23c0e74e5e72f3ccfc8fe46d0370fc8fe4480100e74e5e72a3c0fffffffaf3cc
  | 1, 7 => 0x6efb77fffe54a5452a180ffc9107af080e74e5e72f3cc9bfb546ddd007636e4377ff0fff9107fa080ffcf547ff3c0
  | 1, 8 => 0xfc8f447a23c0ffcff4488100fc8fe47f21b0ffff547aa3c07546f437a3f018b1a18d5c3f18b74e0d0f4cfc8f447a23c0
  | 1, 9 => 0xffcf5e488100fc8fe47f23f0fff9107ffc80ffcf5e7ff3ccfc8900480000e74e5472a3c0937cbbe5de7f66064e3273cc
  | 1, 10 => 0x7606ee3773fcfffdbbc880007636efb77fffffffffeddf7fffff54488100fc8fe47f23f0e74e5e72f3ccfebfefed5f7f
  | 1, 11 => 0x3701b80dc0f89c910488000e74e5e72f1807634abb77effffcf5e7fa180fff9107ffc80fc8fe47a2180e40e447223c0
  | 1, 12 => 0xe74e5472f3c0fffff4488100fc89007f2080f77efff7fffffeb9007f7c80fffb545aa1807636efb77fffe74e5e72f3cc
  | 1, 13 => 0xe74e5e72f3ccf40ee47723f0fff9107ffc80fffffe488100fff9107fa080e74e5472a1801bc1ba0dd03cfff910488000
  | 1, 14 => 0xfc8fe47f23f0ffffffdaa3ff6404ab9222fffffff4488100ffffffffffff9abdabed5e7ffff9107ffc80febfefff7fff
  | 1, 15 => 0xffcffe7ff180e74e5472f1809bfdbbedde7fedcf547aa3c0ffffffc88100e74e5e72f180ffffffc88100fc890bff208f
  | 2, 0 => 0xfc8fe47f23f089c9107ffeffffffffffffff988d006d0240ffcffe488100e74e5e72f3ccfff9107ffc80febfefed5f7f
  | 2, 1 => 0xe7481072f080ffc9107af0800000a1b77effe74e5e72f3ccffff5e7ffd80fc8fe47f2180fc8fe47f23f0ffffffffa180
  | 2, 2 => 0xfc8f447f2180ffff5e48810018b1a18d0c33ffff5e7fffccfff9107ffc80fffff47ffff0ffffffffffff640244122180
  | 2, 3 => 0x6406efb77fff7636efb77ffffc8fe47f23f0e74e5e72f3ccffcffe4881007636e4377d80febfefff7fff7406e43223c0
  | 2, 4 => 0x9bfdb06dde707636efb77ffffffdbbfffeff9889006d0000fff9107af080fffff5c88100fffff47fa3f0fc8fe47a23c0
  | 2, 5 => 0xfc8fe47f23f0fc8fe4485d0ffff9107ffc800006efb77d80fc8fe47f23f0fc8fe47f23f0ffcffe7ff3fc834c1a60d24c
  | 2, 6 => 0xfc8f447a2180e74e5e72f1800376ff80df7ffc8fe47a23f0988da06d0270fc8fe47a23c0ffcffe7aa3c0e54e5472a3c0
  | 2, 7 => 0xedcb545aa180fff9107ffc80e74e5472f3c0fffffffffffff63eeff77ffffc8f447f23c0ffff5e488100fff9107fa080
  | 2, 8 => 0xffcf5e7ff3ccfffffe488100ffcffe7ff3fcffcffe7af3cc9bfdbbedde7f9bfdbbedde7ffffff44881000030a1b77eff
  | 2, 9 => 0xfffff47fa3f0ffffffffffffffcffe7ff1800004aba55e7fffffffffffffe7481072f0800006ef855f7f18b1a18d0c00
  | 2, 10 => 0xe748b1f2f0b37636ef800100ffcffe7ff3ccfc8f447f23c0fffff44881009178b1c58c33febfefff7d8000000bb77eff
  | 2, 11 => 0xfebfefc80100e74e5e72a3c0fc8fe47f2180ffcf547ff3c0efcf5e488100e7481072f0809bfdbbdaa0809bf9105aa080
  | 2, 12 => 0xe40e447223c089c9107ffefffffdbbfffefff7781077fc80ffffffc88100ffcffe7ff3fcfffffffffffffff9107ffc80
  | 2, 13 => 0x640244255f7f9bfdbbedde7ffffffffffffffc8fe47f2180fff910488000ffff5e7fffcce748104080009bfdbbedde7f
  | 2, 14 => 0xffffffeddf7ffffffffffffff77efff7a3f07636efa55f7f0036ef800f7ffc8fe46d03706e874e3a73ccfc8f447f23c0
  | 2, 15 => 0xfc8b447f2180ffcffe7ff3fcffffffffffffe74e5472f180fc8da07f22f0fffdbbfffeffe74e5e72f3ccf77efff7ffff
  | 3, 0 => 0x18b1a18d0c33fff9107ffc80fffffffffffffffb5448810000000000027fffffffffffff834c1a60d0009bf9106ddc00
  | 3, 1 => 0xf77efff7ffff66064e000100ffffffeddf7f9bcdba488000fdcff47fa3f0ffffffffffffffffffc88100febfefff7fff
  | 3, 2 => 0xfff9107af080fff91048827f7636efb77ffffffffffff180fc8fe47f23f0e74e5e72f3cce43e45f22fc3003001800c03
  | 3, 3 => 0xfff9107ff080ffcffe488100ffcffe7ff180fffff47ffd8003701bb7fefffffffffffd8089c9107ffc80643645b22fc3
  | 3, 4 => 0x64024412218003701b80dc0ffffdbbedde7ffc8fe47f23f07cb3e59f2db3fffffffffffffff9107ffc80ffffffeddf7f
  | 3, 5 => 0x7cb3e59f2db37c83e41f21b0f77cbbf7feffffffffc88100ffffffc881001bf1bb8ddc3fe40e447223c0fc8fe45a2180
  | 3, 6 => 0xfffb545aa18000000000027f89c910488000fff910488270e74e5e72f1809bfdbbeddc00edcf547aa3c089c910488000
  | 3, 7 => 0x4ab80027fffffffffa3f018b1a18d00307636efb77d809bc9ba4dd03cffcffe488100fffff47af3c0ffcffe7ff3fc
  | 3, 8 => 0xfff9107ffc80ffffffffa3f0fffff47ffd80fffdbbfffeff0140100080007636efb77ffffffff47ffff09bffffeddf7f
  | 3, 9 => 0x377efffffff47ffff003701b80dc0fffffffffffff0370bb80dc3f9bffffc8810003701b808000ffffffffffff
  | 3, 10 => 0xffffffc88100fff9107ffc80fffdbbfffeff088100080000fffffffffd80febfefff7fff7636efb77fff9bfdbbedde7f
  | 3, 11 => 0xffffffcd8d33fcbfe5ff2ff3febfefff7ffffdc9107fa080e74e5ff2f3ff03701b80dc000006ef80037ff77efff7ffff
  | 3, 12 => 0xfc8fe47f23f0e54e5472a3c0ffffffc88100003001b77eff000000377effe74e5e72f3cc000000122080efcf5e488100
  | 3, 13 => 0xfff9107af080fc8fe47f7ff00000003722f0fffdbbfffefffffffffffd80640244122180ffffffffffffffffffffffff
  | 3, 14 => 0xffffffffffff988da048000067425e12f18cffff5e7fffcce74e5e77fffff40ee47723f0e74e5e72f3cc640000122080
  | 3, 15 => 0xfc8fe47f23fffffffffffd80e74e5e72a3c0e74e5e72f3ccfffff47fffc0fff9107ffc80fff9107ffc807636efb77fff
  | 4, 0 => 0xffffffc8dd0ffc8fe47f7fffedc9105aa0809bfdbbedde7ffff9107ffc8018b1a18d0030e74e5e72f3cc9bfdbbedde7f
  | 4, 1 => 0xfff9b1fffcb318b1a18d0c33f77efff7fffffc8fe47f23c003701b80dc0fffffffc8810f03701b80dc0f000000377ecc
  | 4, 2 => 0x81481040800003701b80d000fc8fe47f23f0febfefff7fffffcff47ff3f0fffff47ffff0fc89007f2080ffffffeddf7f
  | 4, 3 => 0xfc89007a2080ffffffed83709bf9107ffc80fff9107ffc80ffff547fffc0fdcff47fa3f0fffffffaf180efcf5e7af3cc
  | 4, 4 => 0xffcffe7fffff003001b77efffff91bfffc8fffcff47ff3f0f77e5e77ffcc7636efb77fff763000377c807636efb723f0
  | 4, 5 => 0x1ab1ab8d5c3f18b1a1880000fff9107fa080ffcffe7ff3fc89cfffc8837fffffffc88100fc8fe47f23f07636efb77fff
  | 4, 6 => 0xf77efff2f180000000377eff000000000000fcbfe5ff2ff30006ef805f7ffc8fe47f73fcffffffffffffffffffc8810c
  | 4, 7 => 0xfffdbbfffc80fffffffffffffebfefff23f07eb7efbf7fff000000377eff000000050e7fffffffc8810089c910488000
  | 4, 8 => 0xffffffc8d10c000000377effffffffc88100e74e5e77fffffff9107ffc8ffebfefff7fffffffffffa180ffffffc88100
  | 4, 9 => 0xfebfefff7ffffff9107af080ffcff47af180ffffffc881007636efb77ffffff9107ffc80fffff47ffff0fc8fe47f23c0
  | 4, 10 => 0xffc9107ff080888900480000ffffffc88100fc8fe5ff23f3ffffffc88100ffffffc8837ffffffffffffffc8f447f23c0
  | 4, 11 => 0xfebfefff7fffe74e5e72f3ccfffffffffd80fc8b447f21807636efb77fffffff5e7fffccfdcff47fa3f0edcb54488100
  | 4, 12 => 0xfdc9107fa080ffffffeddf709bfdbbedde7ffc8fe47f21806c83441a2180fff9107ffc80fff9105aa080fc8b447f2180
  | 4, 13 => 0xfffb547ffd80ffffffc88d03ffffffeddd00febfe47f7ff0ffcf5e7af3ccfffff47ffff0e74e5e72f3ffe74efff2f3ff
  | 4, 14 => 0x9bffffc88100ffff5e7ffd809bf9106dde7f00000000024cfc8fe47f23f0fff9107ffc80ffffffc881007636efb77fff
  | 4, 15 => 0xe74e5e72f3ccfffffffffd809bc9106dd000000000000000e74e5e52a18003701000dc000006e40003700000003772fc
  | 5, 0 => 0x236ef805f7fe74e5e72f3ccfffffffffffffff9107ffc80e74e5e60d34cfffdbbfffeff000000377effe74e5472f3c0
  | 5, 1 => 0xffffffc88d03ffffffc88100ffffffffffff000244000100000000005c0fe74e5e72f180fdcff4488100003001800c03
  | 5, 2 => 0x9bf9107ffc80e74e5e72ffcfe77e5ff2f3cc18b1a18d0c33fff9107ffef00006ef805f7ffff9107ffeff1374bba5de7f
  | 5, 3 => 0xfdcff4488100fe8fee7f73fcfc8fe5ff2ff3e74e5e458d33fffb54488100ffffffdaa180640244000100ffffffffffcc
  | 5, 4 => 0xffffffe8d34ce74e5472f3c0e74e5e72a180fff9107ffc8089c910488000ffffffcd8d33fc8fe47f23f0e74efff2f3ff
  | 5, 5 => 0x88100080000ffffffffffff7c87e43f23f0fffffffffffffeb9007f7c8003701b808000ffcffe7ff3f0fffdba7ffefc
  | 5, 6 => 0x1234abb77efffc8fe47a23c0f77efff2f3cce74e5e52a18089c910488000fc8fefff23ff0000000000009bffffeddf7f
  | 5, 7 => 0xfff91bfffc8fe74e5e72f3ccffffffffffff000000055c3fffffffc88100fe8fee7a73cc18b1a18d0c337636efb77fff
  | 5, 8 => 0xffffffeddf7ffffffffffffff7781077fc80fff9107ffeff9bfdbbfffeff000000255e7ffffdbbfffeffec8b445a2180
  | 5, 9 => 0xfffffffffd80ffffffc881007636efb77ffffc8fe47f23f01ab1ab8d5c3f1004a0377effffffffc8810003701b80dc0f
  | 5, 10 => 0xfffbf5c88100fffffe7ffd807636efb77ffffff9107ffc801236efa55f7ffc8fe47f23f0fffffffffd80e74e5e72a3c0
  | 5, 11 => 0xffffffffffff67725f92fd8fefc9107af080efcf5e7af3cc66364fb27fcfe74e5e72f3cc000000377efff77efff7ffff
  | 5, 12 => 0xfffffffff3fcfffff47ffff0837c1be0de4f9bfdbbeddc0018b1a18d0c33fc8f447f23c0ffffffffffff18b1a18d0e7f
  | 5, 13 => 0x18b1a1ba72cc0140100080006406ef9223ffe74e5e72f3ccffffffc8837f0006ef80037ffffffffaa3c07636efb77d80
  | 5, 14 => 0xfff9107ffc8089cfffc881009abdabed5e7ffc8fe45f21b07636efb77fffe74e5e72f3ff00000000027fe74e5e72f3cc
  | 5, 15 => 0xe74e5e72f3cce74a5e52f18ce74e5e72f3ccffffffffffffffffffc881001881a00d0030ffffffc88133efc9107af080
  | 6, 0 => 0xffffffeddf7ffe8fe47f73f0fffffffffffff74efe77f3fc7776ffb7ffffffcffe7fa3f089c910488000fff9107ffc80
  | 6, 1 => 0xfc8fe47f23f0fff9107ffc80febfefff7d80e74e5e77fffffffff4488100fff9106ddc000006ef80037f99f9b1cd8c33
  | 6, 2 => 0xffcffe7af3ccfc8fe47f23f0ffffffffffff7636efb77ffffff9107ffc80988dabed027f7776ffb7ffff02300b805c0f
  | 6, 3 => 0x3701000dc00ffffffffffff000000377eff0000000000000006ef80037fffffffffffff7636efb77ffffc8fe47f23f0
  | 6, 4 => 0xfff9107ffc80ffffffffffff988da06d0270fc8fe45a23f0e77e5ff2ffcffff9107ffcb3ffcffe7ff3fcffffffffa3f0
  | 6, 5 => 0x3701b80dc0fffffffc88100ffffffc8810067465e32f3ccfffffffffffffebdabff7efffebf4e7f7fcceffb5fc88100
  | 6, 6 => 0x9bfdbbe8d24cfff9b1fffcb303701b80dc0fffffffffa3f0ffff5e7af180fffffffaf1809bfdbbedde7ffffffffaf3cc
  | 6, 7 => 0x7634abb77efffffffffaf3cc00000000000000064e00034c0006ef800100ec8f447a23c065425412a1807636efb77fff
  | 6, 8 => 0x244000100f77efff7a3f07636efb77fff000000000000ffffffeddf7f7eb7efbf7fff1030a1850c33fffff47ffff0
  | 6, 9 => 0xfff9107ffef0000000377c80fffdbbfffeff123000255c00e74e5472f3ccffffffffffcc837c1be0de4f003001800c03
  | 6, 10 => 0xffcffe7ff3ccefcf5e7af3ccfffffffaf3ccffffffc88100fff9107fa08003701b80d00cffff5e7af3ccefcf5e7af3cc
  | 6, 11 => 0xf77effe5df7ffc8fe4480100ffffffeddf7fffcffe7ff3fce40e447223c0fc8fe47f23f000000000000018b1a18d0c33
  | 6, 12 => 0xe74c1a72f2ccffcffe7ff3fc0000abb77effffff5e4881001370bb85dc3fe74e5e72f3ccffcffe7aa3c0ffffffffffff
  | 6, 13 => 0xfff9107ffc80ffffffffa3f09bfdb06dde70ffcff47ff3f09bfdbbedde7ffc8fe47f23c0ffffffffffff9bfdbbeddc00
  | 6, 14 => 0xffffffc881009bfdbbedde7fffffffc88100e60e4e7273ccfffffffaf3cc00000b80000fffffffc8dd0f7636efb273cc
  | 6, 15 => 0xffffffc8837f0006ef800100e74e5e72f3c0f77efff7fd80ffffffffffffffffffffffff988da06d02709bfdbbedde7f
  | 7, 0 => 0x3701a00d00c7636efb77ffffc8fefff23fffff9107ffcb3ffffffffa180ffc9107ff080fff9107ffc80fc8fe47f23f0
  | 7, 1 => 0xffff5e7ff3cc9bf9107ffc80ffffffc881000030a1800c33000000000000ffffffffffff763000372080fc8fe47f2180
  | 7, 2 => 0xffcffe7ff3fc640244122180fc8da07f22f0fffdbbfffeffffffffeddd00febfefff7fff000000377eff9bcdb06dd270
  | 7, 3 => 0xffff5e7fffccfc8fe47f23f0000000255e7f03701b80dc0ffffffffffff0e77e5ff2ffcf834c1a60d24cfffdb07ffef0
  | 7, 4 => 0x3701b80dc0fffffffdaa18003701b80dc0f0006ef80037ff77efff7ffff640244122180efc9107af080fffdb07ffef0
  | 7, 5 => 0xffffffffffff0006ef80037ffffffffff3fce74a5472f180fffff47ffff0ffff5e4881007406e43723f0ffffffffffff
  | 7, 6 => 0xffffffc881009bfdbbed8270fc8fe47f21800881000800008bf9107ffc80f77efff7fffffffffffaf3cc9bffffc8837f
  | 7, 7 => 0x8ab90bc85c0f000000000000000000005e7f7636ef80037fe74e5472f3c0e74e5e72ffcf9bfdbbedde7ffebfe47f7ff0
  | 7, 8 => 0xfc8fe47f23f067465e32f3cce74e5e72f3ccffffffffffff83781bc0dc0f03701b80dc0fe74e5e72f3cc8bf91bc8dc0f
  | 7, 9 => 0xffffffeddf7f000000050c33e74e5e72f3ccfc8fe47f23f003701b80dc0ffffffffffff0fdc9107fa08089c910488000
  | 7, 10 => 0x99c9b04d8030fffffffaf3c0ffffffc881009bfd1a488000febfefff7fff763000377eff7636efa0534cfc8fe47f23f0
  | 7, 11 => 0x9bfdbbedde7ffff9107ffc80ffffffeddf7f18b1a18d0c33fff9107ff08076300000000089c910488000fcbfe5ff2ff3
  | 7, 12 => 0xe74e5e72f3cc03701b80dc3ffff9107ffc80edcf54488100fdcff47fa3f0014010008000643245922d83ffcf5e7ff3cc
  | 7, 13 => 0xffff5e7fffccffcffe7ff3fcfebfefff7fffffffffc8dd0f18b1ab8d0c3f18b1a18d0c337634abb77c80fff9107aa080
  | 7, 14 => 0x89c91048800064024412218003701b80dc0f89c9104880007636efb27180ffcffe7ff3fcfc8fe47f23f0efcf5e7af3cc
  | 7, 15 => 0x3741ba0de4fffffffffffff9bfdbbedde7fffffffcd8d0003701b80dc0ffffffffaa3c0fc8fe47f23f0640244122180
  | 8, 0 => 0xfffff5fffff3fffff47fa180f77efff7ffff66064e3271800000003772fcfffffffffdb3ffffffcd8d00e74e5e72f3cc
  | 8, 1 => 0x7636efb77fff0006ee00037c18b1a18d0c337776ffb7fffffffffffaa3c0ffffffffa3f098bda1cd0c33e74e5e72f3cf
  | 8, 2 => 0xa1800000ffffffc88100fff9107fa080e74e5e72f3cc1881a00d0030ffffffc8810018b1a18d0c33ffffffffffff
  | 8, 3 => 0xfc8fe47f23f01ab5abad5e7ffdcff47fa3f0e60e4e7273ccf77efff7fffffc8fe47f23ffffffffeddf7fffffffeddf7f
  | 8, 4 => 0x1234aba55e7fe74e5e72f3cc640244377fffffcff47fa3f018b1000d0c00ffffffffffff03401a00d00c0000a1800033
  | 8, 5 => 0xf77efff7ffffffcffe7ff180ffffffeddf7f0000a18000330006ef80037fffffffc8810067465e32f3cc02040a20524c
  | 8, 6 => 0x6ef80037ffff9107ff08066064e3273ccefcf5e7af3cc7606ee3773fcffffffc881009bfdbbedde7f
  | 8, 7 => 0x7636efb77fff1234abb77eff0000001222ff9abdabed5e7ff77efff7ffffffcffe7fa3f07636efb77ffffffdbbfffeff
  | 8, 8 => 0xffffffc8810003701b80dc0ffc8fe47f23f0640244122180fc8fe47f23f0e74e5e72f3fce54e5472a3c0fff9107ffc80
  | 8, 9 => 0x7c87e43f23f0ffc9107ff080fff9107ffc80e74e5e72f3ccffcffe7ff3fcf77effc081009bfdbbedde7ffc8fefff7fff
  | 8, 10 => 0xffffffed8370e74e5472a3c0fc8fe47f23f0003001800c03ffffffffa3f0e74e5e72f180000000122080ffff5e488100
  | 8, 11 => 0xf77efff7ffff988da06d000083481060d000ffff547ffd80ffcfffc88100fffffffffffffffffe7ffd80fc8fe47f23f0
  | 8, 12 => 0xfff9107ffc8ffc8fe47f23f0ec8f447a23c003701b80dc00fffff47ffff0640000377efffc8b447f2180fc8f447f23c0
  | 8, 13 => 0xfffdbbfffc80e74e5e72f3cc988da06d5e7ffff9107ffc801030a1850c33e74e5e72f3ccfff9107ffc80fff9107ffc80
  | 8, 14 => 0x18b1a18d0c33fffffffffd8ffff9106ddc00efcf5e7af3ccfffff44881007606ee0001000006ef80037ffff911fffc83
  | 8, 15 => 0xfff9107ffc807eb7efbf7fff03701b80dc0f18b1a18d0c33ffff5e7fa3c0fff9105aa08018b1a00d0c30ffffffc8837f
  | 9, 0 => 0xfff910488000febfe47f23f0e74e5ff2f3cfffcffe7ff3fc7636efb77fff18b1a18d0c30ffff5e7fffff9bfdb0488000
  | 9, 1 => 0xfcbfe5ff2ff30006ef80037f003001800c030881000d0c3389c9104880001036ef850f7fe74e5e72f3cc740000372080
  | 9, 2 => 0x9bfdbbedde7f0006ef80037f89c910488000e74e5e72f3c0fffdbbfffeff89c910488000edc9107aa080fc8fe47f7fff
  | 9, 3 => 0xffffffffffff1234ab800000ffffffe8d34c0000003272cc9bfdbbedde7fe74e5e77ffff834cbbe0d27ffe8fe47f73f0
  | 9, 4 => 0x377efffffffffffffffffffe7ffffc660000327080fc89007f2080fc89006d0000fffffe7ffffcfff9b1c88000
  | 9, 5 => 0x6ef80034cffffffffffff7eb7efbf7ffffebfefff23f0fffd1a7ffecc02300b800000f77ef477fff0fffff47ffff0
  | 9, 6 => 0xe7481a72f08cf63eefc00100ffffffffffff9bf91068d000fffffffffffff77efff2f3ccf74efe77f3fc7636efb77fff
  | 9, 7 => 0x8bf91048dc00000000377eff9bf9106ddc00640244122180fffffffffffffcbfe5cd0d337636efb77fffffffffffffff
  | 9, 8 => 0x64e00034cfcb9a1ff2cb3fc8fe45a218003701a00dc0cfff9b1cd8c33ffff5e7fffccffffffc8810076364e3273cc
  | 9, 9 => 0xfff910488000834810408000f7781077fc8076364e377fcc1030a1b77eff9bf9b1eddc331004a0250270febfefc80100
  | 9, 10 => 0x814810408000834c1a65de7fe74e5e77ffccfffffffffffffff9104d8c00ffffffffffff18b1a18d0c33fdcff47fa3f0
  | 9, 11 => 0xf77efff7ffffffffffffffff000000050c33fc8fe47f2ff3ffff5e7fffccfffd1a7ffeccffffffffffff834c1a408000
  | 9, 12 => 0x763000377c80fffffffff3fcfffdbbfffefffff91bfffc8ffffffffffd80ffffffffffff088100080000fe8fee7f73fc
  | 9, 13 => 0xffcffe7ff3fcfffff47ffff0feb900480000ffffffffffff0004ab80000089c910488000fffdbbfaf080fc89007f2080
  | 9, 14 => 0x66064e3273ccf77efff7ffcc66064e20534c834c1a77feff988da0680240000244000100e74efff2f3ccffffffffa3f0
  | 9, 15 => 0xfc8fe4480370fffffffffd80ffffffc8df7f834c1a72f2cc7636efb77ffffc8fe47f23f0000000000000fffdbbedde7f
  | 10, 0 => 0x9bfdbbfffeff000244122180fff9107ffefffffb547ffd8089c9104d8c33febfefff7ffffffdbbfffeffffffffffffff
  | 10, 1 => 0x640244122180fffffffff3fc02300b805c0ffffdbbfffeff7406e4372180e40e447223c0f77e5e77ffcce74e5e408100
  | 10, 2 => 0xfff9107ffc80888900480000000000000000000000122080fffdbbfffecc0000001220809bcd1a6dd24c7606ee3773fc
  | 10, 3 => 0x76000037708018b3e58d0d3364024412218003701000dc00fff9107ffc807eb1a1bf7cb3fdcff47fffff014010008000
  | 10, 4 => 0x9bfd1a6dde4c76364e377fcc640000122080febdabff7effe40e447223c00006ef9223ff0376ff808100e74e5e608340
  | 10, 5 => 0xffffffffffff64024412218066064e3273ccf77efff7ffff0000003720806606efb273ffffffffeddd0066064e377fff
  | 10, 6 => 0x3701000800000000000000f9bfdbbedde7fffffffffffff66324f927d8ffff91bc8dc0f000000377c809bffffffffff
  | 10, 7 => 0x98bda1ed0e7300000000500c1204aa25527cffffffffffffffcffe7ff3fcfc8fefc80100f77e5e77fd80ffffffffffff
  | 10, 8 => 0x8889007f22f06406ef800100fffdbbedde7ffe8fee480100ffffffffa3f0febfefed03709bf91beddc0fffffffffa3c0
  | 10, 9 => 0xe7481072f2ccfff9107ffeccffffffffffff640244000100ffffffffffffffffffffffff99f9b1fffeffffff5e7fffcc
  | 10, 10 => 0xffffffffffff7406e4000100fffdbbfffeff08b101880c03e60e4e7273cc9bffffeddf7ffffd1a68d24c000644000340
  | 10, 11 => 0x7606e43773f0efcf5e7af3ccfffffffaa180000000122080fdfbf5dfadb3763644377fc0fffff47ffff00000ab80003f
  | 10, 12 => 0x7406e43723f0fffffffaf3cc00000000027ffffb547ffd80123000000000000000000000fffffffffffffffdb0488000
  | 10, 13 => 0xffffffc8810002000a00500cfffdbbfffefffffffe7ffffcffffffffffff0000000000009bfdbbedd27c003001800000
  | 10, 14 => 0x1bf1bb888000fffffffffff07636efb77fff9bfdbbfffeff9bfdbbedde707636efb77fff834e5e60d34cffffffffffcc
  | 10, 15 => 0xfc8fe47f23f01881a00d0030febfefff7ffffff91bfffc806402441223ffe74e5e72f3c0fc8fefff7fff0000a1800033
  | 11, 0 => 0xe74efff2f3ff003001800c030000000000001881000d0000e77e5ff2ffcf0006efb77fff9bf9bbcddc3f
  | 11, 1 => 0xffffffc88370fffffffffffffdfff5ffaff318b1a18d0c33efcf5e4881001000002500001030a1800000fffffffffd8f
  | 11, 2 => 0x7436e5b72ff3fffffe7ffff0ffffffffffff0376ffb7ffff000000172cb3820c0a60524cffffffffffff7ff3ff9ffdbf
  | 11, 3 => 0xe4080040000066064e3273ccffcffe7ff3f0fffffe7ffffc9bf9106ddc00f77efff7fd8000000b80027f7406443723c0
  | 11, 4 => 0x988da06d02709bfdbbedde7f800c00400000ffffffffffffffffffc8837f1234aba55e7f99cdb06d8270fffdbbfffeff
  | 11, 5 => 0xffcffe7ff3fc9bffffeddf7f1234aba502707636ef922180640000000000fffffffffd80e60e4e7273ccffff5e7af3cc
  | 11, 6 => 0x67765fb2ffcf89c910488000640244377fff763000377c80f77efff7ffffffffffffffff7776ffb7ffffffffffffffff
  | 11, 7 => 0xffffffffffff000000000000000000000000ffffffe88340ffffffffffff923cabe55e7fffff547fffc0ffffffffffc0
  | 11, 8 => 0x1234aba55e7ffffffffffffffffffffffffffc8fe47f23f09bf9106dde7f7636efb77fff9bfdbbedde7ffffdbbedde7f
  | 11, 9 => 0x1230ab855c3ffffffffffffffffffffffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe000000000f80060030000c700060031c43610668335d5fff0007ffc00ff1ffe80000000ed996cca2a0000000001c0
  | 0, 1 => 0xd986cc228f80e007f0000ff00007ff0000000007fffffffffff800000c000007cc000f80fe07f0000c70e1e70f3cc
  | 0, 2 => 0xff0000700000c00e00000000000d986cc228f800607f0000000d986c0220f80fe07f03f036f066833400000000000000
  | 0, 3 => 0x38f1e18f0fff000fff8003fff80fe07f0000c70e1e70f000ff0ffe000000c0e0007cc80000ed996ccbeaff12669335d5
  | 0, 4 => 0xc70000700000f80060700000c70006000000c9ef997ccbffc70f9e000000c700007cf0003000600301d0fffffffffe3f
  | 0, 5 => 0xc00f98000000ff1ffffffffff800600301d0ff00007f0000f80fe00000000600060031c4361066833400f80e00000000
  | 0, 6 => 0xfff0060031c4f8eff9000000c7000070f00007ffff80fe3fff10007ff400c00f807c03e0ff0000000000c00e00700000
  | 0, 7 => 0x3f1066833415fff000003000c70f9e000000c00e007003c0c70f9e7c03e0c00f80000000f80fe00001c038f1e1ffffff
  | 0, 8 => 0xed99000000361066800000c70e1e7003c0c9ef997cca2ac00e1870c3c8000d806c0220000c1860c208381fff8307ff
  | 0, 9 => 0xfff066800000fff00073f400f80fe07003c0c70e1e000000f80fe0030000c70e1e7033c0fff000000000fff066833400
  | 0, 10 => 0xcff21f90fc0f00e0006cc800f800007fc00038f1ff8f0c3fffffff80000ff800007f0000c70e0070f3c0000ffffccbff
  | 0, 11 => 0x7f01f8fffffc002001001c0f8e0007fc800f8e27913c9dafffe60000000fffffffffc0038f1e18f0c3336fdff800000
  | 0, 12 => 0xfffe1e000000c00e1870c3c8f80fe0130000c70e1e10300036f000033400cf0f9e000000ffffe0000000fff000000000
  | 0, 13 => 0xf00fe07f03f0060c1e60f3cc00ffff800ffffff066fffc00300de06f03f0fff006000000c7000670f000fff066933400
  | 0, 14 => 0x7f007fffffffe1fe680000000ed996c02203000600301d0fff266800000c9e066fcc9d5ffffff8335d5fff00070f000
  | 0, 15 => 0x300de06f03f0f80e007fc3c0fff060033400c90200100000ffffff8000003ff1ff8ffc3f07f01f80f00cc70e1e700000
  | 1, 0 => 0xf800607f01d0c7ef9f000000f61e66f337d50000000001c0c7000670f1c400ec186cca0836100003340036f0006ffc00
  | 1, 1 => 0xc0ef99000000000d800001c0c70f9e7cf3ccfff0668335d507f01f80fffffffe1e7fffc006e1870c39e6c70c1e70f3cc
  | 1, 2 => 0xfff0000003ffc70e1e70f3ffff000070f000c9effffccbff000d986cc3e8f80e007f03c038ffff8f0fff36fdffefffff
  | 1, 3 => 0xf80e007003c0c7000670f000f80fe00301d000ed99000000361066800000c80f807c03e0c00f987cc3e8fff000700000
  | 1, 4 => 0xc0ef997ccbea000c006002000001e1ffffff07f01fff03f0ffffff833400f80ff800000036fdffefffff36fdff800000
  | 1, 5 => 0xc70e0000000000e0006cc800000c186cc208361f9903362a00e000000000f80fe000f00cfff266fffc00ff1266ffffff
  | 1, 6 => 0xc0000070000000e000000000c00e007c03c0c70e1e7003c0f80fe06c0220f80060000000c70e1e7001c0fffffff0f3cc
  | 1, 7 => 0xfffffffffc70e1e70f3ccc7000070f000c70e1e0031c400e266ecc9d53610600335d0ffe0007f0000ff0e007ff3c0
  | 1, 8 => 0xf800000001c0ff0fe0000000f80fe07f0030fffe007003c031e07903c9da38f1e18ffc3f38fe1e0f0fccc00e007003c0
  | 1, 9 => 0xff0e1e000000c00f800001c0f8e0007cc800c70e1e7cf3ccf80000000000c70e007003c0000c1860c2080600060031c4
  | 1, 10 => 0x600060031c4fffd9900000036106683340036fdff800000fffe00000000f80fe0030000c70e1e003000f80fe0000000
  | 1, 11 => 0x7f01f80fc0fcfff9ffcfe2fc70006003000361000033400ff0e1e7f0000fff000033400f80fe0700000000c006003c0
  | 1, 12 => 0xc60e0070f3c0feffe00000003000006f0000c70e1e70f3ccf800007f0000fff2669335d53600660331d4c70e1e70f208
  | 1, 13 => 0xc70e1e7033c4c00e007003c0c7e0007cf800fffffe000000fff0007f0000c70e007000003f01fe0ff03cc7e000000000
  | 1, 14 => 0xf80fe06f0220ffffff93362aff1d9913362af8efe0000000c00f987cc3e8000d806c0220fe10007ff400f80fe07f03f0
  | 1, 15 => 0xff0ffe7ff000c7000070f0003ffdffeffe3fc90f987cc3e8ff0ffe000000c70e1e00300006ed9f000000f8001fff000f
  | 2, 0 => 0xf90fe07f03f0c9ef997ffffff8ef997fcbea000c006c0200ff0f9e000000c70e1e70f000ff00007ff000fe1fe6ec0220
  | 2, 1 => 0xc0000070c000f8000070c000000ff9ffffffc00e187003c0fff0067ffc00f80fe06f0000f80fe06f03f0fff066ff0000
  | 2, 2 => 0xf800007f0000fffe1800000038f1e18f0df736fc1e6fffccfff00000300030e0606fc9d0fff066fffc00ff1fff9337ff
  | 2, 3 => 0xff1fffffffff0600060001c03000606f01d006000660f1c4ff0fe6000000361060033400fe1fe6f337d53000600001c0
  | 2, 4 => 0xed806cca203610600335d0f8ed997fca2a0000006c0000fff00060f000ffffe1800000fff0600301d0c00f807003c0
  | 2, 5 => 0xf81fe0ff07f1f80fe000fc0ffff0006ffc00000ffffffc00000d806c03e0f80fe07f0220f81ff8ffc7f9381c78e3c619
  | 2, 6 => 0xf80e00700000060c1e60f00007ffff80fffff80fe07003f0071d86ec3625f80fe0700200c00f987003c0c10e187003c0
  | 2, 7 => 0xfffffffffffff8e0007f0000c00e0070c3c036fdff8335d5c00e007003c0f80e007f0200c7ee1e000000c7e0007c0000
  | 2, 8 => 0xff0e1e7ff3ccff1ffe000000ff0ffe7ff3fcff0ffe70f3cc00ed9960c20800ed996cc800fff06000000000f1e1ffffff
  | 2, 9 => 0xffffe07f03f0c7ef9f7cfbeeff0ffe033000000d996cca2a36f066effdd5c70000003000000fff8fffff38f1e18f0c00
  | 2, 10 => 0xc701e1f0f033361066fcca2af80ff87fc208f800007f01c0ffff80000000f11e78f3c619f80fe07f000000001fffffff
  | 2, 11 => 0xf80fe0000000c00e187003c0f80fe07c0000c00e007cc3c0cfee1e00000006000060f00000ed991335d500e000133400
  | 2, 12 => 0xc000007001c0c9ef990335d5ff00007ff000f7100073f400ff1fe6800000c70f9e7cf3ecf8eff97fcbfafff0007f0000
  | 2, 13 => 0xff1266ecca2a00ed997cca2af8eff97fca2af80de07f000036f000000000fffe1e7fffccc70000000000000d98000000
  | 2, 14 => 0xffffe000000036f0668335d5c70e1e7003c006000600000038ffff830ffff80fe00000000ee1870c39e6300c006f03c0
  | 2, 15 => 0xf802607f0000f80ff87fc3f8fffffffffe2ac70e0070f000f800007f0000fffd997ffe2ac70e1870f3c8361c7ee3f7dd
  | 3, 0 => 0x3ff1e78f3c37c7e00070f000fffffffffc00fff206000000000f990003ffc7ef9f7cfa2a000c1860c00000e000000000
  | 3, 1 => 0xf71e7e8335d5060006000000ffefff6cca2a000d98000000c10f987cc3e8f8eff90301d036f066800000c60f867c33e4
  | 3, 2 => 0xf7f00070f000fff0000001d5300060030000fffffffff000f80ff97f03fa000c1860c3c8c0fe01f00fc33ff067833c17
  | 3, 3 => 0xfff0007ff000ff0066000000f80ff8030000ffffe07ffc0007f01fffffff36fdffeffc00c9e0007ffc0000f001800dc3
  | 3, 4 => 0xfff267933dd73ff07f83fc1ffff000000000c00f807c0220fff3e79f3df7361dfeeff7fdff1000033400ffffff900000
  | 3, 5 => 0xc7e3871c39e6c003801c01e0c7000070f000ffefff000000361dfe8000003f11fe8ff43dc0ee01700bc2f80fe01001c0
  | 3, 6 => 0xfff2669334000000000003ffc9e000000000fff0000003f0c70e1e70f20800ed996cc800c9ef997ccbeac90f987cc228
  | 3, 7 => 0xd9900022affffffff03f038f1e18f0030361ffffffc00ff0ffe7ff23cff1ffe800000ffffe070f3c0060d9e6cf3ec
  | 3, 8 => 0xfff00003fc00ffffff8301d0fff0607ffc00fff0007ffc0007f01f80fc0f361fff8337ffffefe07ffbf000efffeccbff
  | 3, 9 => 0x381060ffffffffffe07ffff0fff27f93fc1fc7ef9f70f3cc07f1ff80fc3f00edff80000007f01f803405ffffe6fffff5
  | 3, 10 => 0xffffe6800000f7f0007cf800fff060fffc1108e1810c0822fff266fffc00fe1fe68335d53610668335d500ec18000000
  | 3, 11 => 0xffffff830411f81fe0ff07f1fe1fe6ff37f5f9e0007fc800c70e1ff0f3ff07f01f80fc00071fff8037fff71066f3f5d5
  | 3, 12 => 0xf80fe00001c0c10e1870c3c8ffff9f00000000f001ffffff0000007ffdd5c70e0670f1c40000007fffffcfef9f000000
  | 3, 13 => 0xffe00070f000f80fe07ffff00000007f03f036f0006ffc00ffffffff3400c702061031c4fff066fffdd5f80ff87f03f0
  | 3, 14 => 0x6ed9f6cfbee000d80000000c7021e10f1ccf7fe1e7fffccc70e1e70f3ccf00e607303d0c70e1e70c3c8ff1000133400
  | 3, 15 => 0xf80fe07f03fffffdfffffc00c70e1e0001c0c70e0670f3c4ffffe07fffc000e0006cc800fff0007ffe203600060331c4
  | 4, 0 => 0xffffff80fc0ff80fe07ffffffff0007ffc0007fd9fecfe2f36e0006ff80038f1e1830010ff1e7ef3f7dd38fdf9efce3b
  | 4, 1 => 0xfff060fffc1138f0608f0c11f71e7ef3f7ddf80f807f03c007f19f80fc2fffffff80000a00e01900c80a0000007fffcc
  | 4, 2 => 0xc10e1870c20807f01f80f000f802607f01d0fe1066ff35d5f80fe07fc3f0ffffe07ffdd0f80000030000ffffffecca2a
  | 4, 3 => 0xf80000700000ffffff800000c9e0007ffc00ffe0007ff800fffe007fffc0f90ff87fc3f8fffffff0f000cfef9f7cfbee
  | 4, 4 => 0xff0ffe7fffff38f061fffffffff01ffffc0fff0fe07ff3f0c70e1e70f3cc3710668335d50600000030003610668301d0
  | 4, 5 => 0x3e11e68f343538f1e1800000f8e0007f0000ff1ffefff7fdc9effffccbfffffe7e800000f80fe07c03e03610668031c4
  | 4, 6 => 0xf71066f0f000c902007fffff0000007cca2af8ffe1ff0ff3000fff80fffff80fe07fc3f8f8e0607fc9d0ffffff80000c
  | 4, 7 => 0xfff0007ffc00f80ff87fc3f8f80fe07f03f03e11e68f35f50800007fffff0000000f0ffffffffffcca2ac9ef99000000
  | 4, 8 => 0xffffff803004000f997fffffffffff830411c70e1e7cfbeefff0007ffe2ffe1e66ff37d5ffffff830000feffff800000
  | 4, 9 => 0xf80fe07003c0c7e00070f000ff0fe070f000fffdff8000003710668335d5fff0006cf800ffffe07f37f0f80fe07f0200
  | 4, 10 => 0xff000073f000c80f807c0220fffff9000000f80fe1ff03f3ffffff900000ffffff80022aff0ffe7ff3fcf80e607f03d0
  | 4, 11 => 0xf80fe07f0000c70e1e70f1c4f8eff9030000f802607f01d03e10668335d5fff0067ffdc4f9eff97fcbfaffffff800000
  | 4, 12 => 0xf900007fc000ffffff80000000ed806cca20f80fe07f01d0f803e01f01f0f7f0007ffc00fff000133400f802007f01c0
  | 4, 13 => 0xfff266fffdd5ffffff800c03ffffff800000f80fe07f03f0ff0e1e70f3ccfff0607ffdd0c70e1e70f3ddc70f9f70f3ee
  | 4, 14 => 0xefff800000fffe1e7ffc0000e0006ccbff0000000003ccf80e607f03d030e0006fc800ffffff80022a3610668335d5
  | 4, 15 => 0xc70e1e70f3ccfffffffffe2a0000006cc000000f997cca2ac70e1e0031c407f00000fc00000fe00003f00000007ff3fc
  | 5, 0 => 0x61fff8037ff060c1e60f208fffff97ffe2afff0007cf800c70e1e60c208fff006fffc05071006ffffffc70e007033c0
  | 5, 1 => 0xffffff803c0736fd9f00000036fde6effff5000fff8003ff00000000fc0fc70e1e60f000f9eff900000000f001800c03
  | 5, 2 => 0xe0007ffc00c70e1e70ffcfc71e1ef0f3cc38f1e1830411fff0007ffe20000ffffcfffffff0007fffff07f01f80fc0f
  | 5, 3 => 0xf90ff8000000f80fe07f03f0f80fe1ff0ff3c70e1e0f0c33fff2668001d5ffffff9335d5ff1266800000ffffffffffcc
  | 5, 4 => 0xffffff800000c7000070f1c0c70e1e000000f8e0006fc800c1ef997cca2affffff8f0c33f80fe07fcbfac70ffff0f3ff
  | 5, 5 => 0x8ef990c0a2aff1ffefff7fd3800600f01d0ffffff833400fe10007f340007f01f800000c70f9e7cf220fff0007ffc00
  | 5, 6 => 0x7ffffff80fe06003c0c70e1e70f3ccc70e1e1031c4f9fff9ffce3bf80fffff03fff9126093041100efffecca2a
  | 5, 7 => 0xfff006fffc05c71e1ef0f7cdc7ef9f7ccbea0000000ffc3fffffff830411fe0fe60031c438fff98f0e3b3610668301d0
  | 5, 8 => 0xc7ef9f6cca2afffe1e7fffccc7000070f000fff0007ffe2a00ed997fffff0000006cca2afffc187ffe08f80fe07f03f0
  | 5, 9 => 0xfefff9033400f8efff8000003610060335c4300de06c03e03ef1e78f3c370000007fffffffffff9304110ff01f80fc0f
  | 5, 10 => 0xfff3e7800000fffffe7ffc003610600301d0fff2007ffc00000fff8003fff80e600301d0ffffff830000000c180001c0
  | 5, 11 => 0x30edf96fcbfafff27f93fddfcfe00070f000cf0f9e7cf3ec0610068035c5c60c1e70f3cc0000007fcbfaf71e7ee3f7dd
  | 5, 12 => 0xfffffffff3fcff1fe07ff7f007fc1fe0fe0f00ed9900000038e1e10f0832f80e007f01c0f8edf97fcbfa38f1e1ffcfff
  | 5, 13 => 0x38f1e1f0f3cc00e01900c80aff1fff9337ffc70e1e60f3ccffffff8003ff000fff80022ac0ef997003c0361066fffc00
  | 5, 14 => 0xfff0007f3400c9efff800000061d86ec3625f80fe01f01f0ff12669335d5c70e1e7cfbff0000007ccbffc70f9e70f3ec
  | 5, 15 => 0xc00e0070c3c0c70e1e70f3cc060c1e0031c4fe1ffefff7fdff1e7e8000003801e00f0030ffffff800033fff0007ffc00
  | 6, 0 => 0xffffff80022af80fe07f03f036fdffeffdd5c70e1e70f3cc37f07f83fddfff0ffe7f03f0c8ef997cca2af0e0007fc800
  | 6, 1 => 0xf80de07f0220fff0007ffc00fe1fe6ff3400c70e1e7fffffff1fe0000000fff000000000000f9f0003eef9fff9ffce3b
  | 6, 2 => 0xc70f9e70f3ccf80fe00303f0c70f9e7cf3ec0610068035c5fff00070f000000d996c022a36f07f83fddf061006803405
  | 6, 3 => 0x7f00680fc05fffdffffffff0000007ff7fdc90200100000c90fff9003ffc7e0067cf9c43000668301d5300de07f03f0
  | 6, 4 => 0xc7e0006cf800f8eff96fcbfa000d80000000f80fe01303f0c71e1ef0f7cdfff060fffc33360dfe6ff3fcffffff830000
  | 6, 5 => 0x6f00680fc05ffffff90022affffff80340507001e00f1ccfffffffffdd5f800007f0000f80e007f03c0ffffff800000
  | 6, 6 => 0xed9960c208fff1e1fffc3307ff9f80fe2fc7ef9f7c03e0fffe1e70f000ffffff80300000e00060c000ff1ffef0f3cc
  | 6, 7 => 0x300000030000c7ef9f70f3cc00e001000802000e1e0003cc000fff8001d5c80f807003c0fff27f93fddf36f067833dd7
  | 6, 8 => 0x2668001d5f71e7ef303d0361066830000000f9900022a30edf96cca2a3ef0668f3dd5301060830411f8efe07fcbf0
  | 6, 9 => 0xfff0007ffff00000007ffc0036fd996ffe2a000000000000c70e0070f3ccfffffff3f7cc00ec1960ca0a07f007803c07
  | 6, 10 => 0xff0ffe7ff3ccc70f9e7cf3ecffff9f70f3ccffffff900000fff00003000007e01f00f00cfffe1e70f3cccf0e1e7cf3cc
  | 6, 11 => 0xf71e7ee0c208300de000000036fdffecca2aff0ffe73f3dcc00e000001c0f00f807f03e007100680340538f1e18f0e3b
  | 6, 12 => 0xc70c1870f208c70f9e70f3cc0001fffffffffffc1e00000037f07f83fc1fc70e1e70f3ddff0ffe7003c0ffffffefffff
  | 6, 13 => 0xfff0007ffe2afffffffc03e000e0006cc800c70f807cf3e006fd9fecfe2ff80fe07f03c0fffdfffffe2a00e0006cc800
  | 6, 14 => 0xfef066800000c9ef997cca2affffff833415c00e007003c006ed9f0031c400001f80000fffffff8034053610668031c4
  | 6, 15 => 0xffffff8001d5000fff800000c70e0670f3c0c70e1e70f000ffefff7ffbfef8efe07fcbf00000006c000000e0196cc80a
  | 7, 0 => 0x7f01e00f00c060006003000f80ff97f03fafff0007ffc33ffffffff0000ff00007f3000f8e000030000f80e007f03c0
  | 7, 1 => 0xfffe1e7ff3cc00e0007fc80036ffff80000000f1e1800c33cf1206903405fff066ff35d5361000030000f80fe0730000
  | 7, 2 => 0xc70e1e7cf3cc3610668335d5f80d807f0220c7ed997cfa2affffffecc800f81fe0ff07f10000006fffff000d806cc220
  | 7, 3 => 0x6e0066cf9c4f80fe07f03e00000006ccbff07e01f00f80efffffffffff0c7fe1ff0ffcf070c1e60f20cfff0007ffc00
  | 7, 4 => 0x7f01f00fc0effffff93340007f00680fc05000dff8003ff060c1e60f3ccff12668335d5cfe0007cf800fffd807ffe20
  | 7, 5 => 0xffffffffcbfa000fff8003ffc70f9e7cf3ecc7020670f1c4fffde07ffff0ffff9f0000000000000001c0f71ffefff7fd
  | 7, 6 => 0xf8fff980000000ed996c0220c00f807c000038f1e18f0c33cff0007ffc00c7000670f1c4ffffff8031c400efff8003ff
  | 7, 7 => 0xce1f86fc36253810608304110000007cffff361fff8003ffc70e1870f3c8c70e1e70fbce00ef996cca2afe1fe07f37f0
  | 7, 8 => 0xf80f807f03e0070e1e00f3ccc70e1e60f208ff1ffe8335d5c7fe1ff0fe0f07f01f80fddfc70f9f70f3eecfff9ffcfe2f
  | 7, 9 => 0xffff9f6cca2a0000000f0c33c60e1e70f3cc300de00301d0cfff9f90fe2ffffffffffe20f9ef997fca2ac9e0007cc800
  | 7, 10 => 0xf90ff87fc238fffffff0f3c0ffffff83001000ec18000000f800607f01d03610007fffff361066800000f80fe07f01d0
  | 7, 11 => 0xef997cca2afff006fffc05f8eff96cca2a38f1e1ffce3bc7e0007cf000361000000000c9ef997fce3bc0ef817c0be2
  | 7, 12 => 0xc00e1870f3cc07f01f80fc3ffff000fffc01c9ef99000000f80ff87fc3f801e01900c80afff267933dd7f80e187fc3c8
  | 7, 13 => 0xc7ee1e7cfbccff00667ff1d4361de6ef37f5ffffff80000038ffff8f0e3f30e1e10f0832361000033400c0e000700000
  | 7, 14 => 0xc9ef997cca2aff126693340007f01f80340500ed996cca2a361066803000f70ffe7ff3fcf80fe07f03f0cfef9f70f3cc
  | 7, 15 => 0x7f01f80fc0ff0eff97fcbfa00ed996cc228ffffff8f0c0007f07f80fc1ffffffff003c0f80fe07303d0f802601301d0
  | 8, 0 => 0xffffe1fffff3ffffe07f0000f71e7ef3f5d50600060030000000007cf3ecffffff833411ffffff830400c7000070f1c0
  | 8, 1 => 0x3610660335d4000ffe0003fc38f1e08f0c3130e07903c9daffffff8001c0f8eff97f03f038fde18f0c33c70e1e70f3cf
  | 8, 2 => 0x1e1800000ffff99000000fff000730000cf0e1e70f3cc38e1e10f0832cfef9f00000000e1810c0822fffff97ffffa
  | 8, 3 => 0xf81fe0ff07f138f1e18f0c33f90ff87f03f0c60e067033c43610668335d5f80fe07f03fafffffffcca2afffdffecca2a
  | 8, 4 => 0x6cca2ac70e1e70fbceff1266fffffff80fe07f03f038f0000f0c00ffffe07ffff007001e00f00c3811e1830433
  | 8, 5 => 0xf710668335d5f80ff87fc000ffffffecc8000001e1800033000ff90003faffffff80000a06001e00f1cc000000000000
  | 8, 6 => 0x38f061830c13000fff8001d5ffe0007ff0000000000001c0cfee1e7cfbcc3600660331d4f7f066800000c1ef997cca2a
  | 8, 7 => 0x361066ffffff0000000335d50000007fffff38fde1ef0e33ff1e7ef3f7ddf80ff87f03f03610668001c0ffed997ffa2a
  | 8, 8 => 0xfeffe680000007f01ffcfe2ff80f807c03e0ff10668335d5ff1fe6ff37f5c70e1e70f3fcc10e0070c3c0fff0007ffc00
  | 8, 9 => 0x3801e00f01f03600006ff000fff000133400c00e1870c208ff0e7e7ff3dcc70e1e00000007ed9f6cfa2ef80ff97fcbfa
  | 8, 10 => 0xffffffec0220c00e007003c0f80de07f03f038f061830c1336fdffef03f0c70e1e70f1c4c902001335d5f8ee18000000
  | 8, 11 => 0xf00e7873c3d8000d806c000000000060c000fffe007ffc00ff0fff800000ffffff8301d0fff0667ffc00f801e07f01f0
  | 8, 12 => 0xfff0007ffc0ff80fe06f01d0f80fe07f03f007f01f80340036fde06ffff0ff10007ffffff800607f01d0f80f807f03e0
  | 8, 13 => 0xfffd997ffc00c70e1e7cfbee000d806cca2afff0007fc80030f061830c13cf0e1e70f3cc06e0006cf800ffff997ffe2a
  | 8, 14 => 0x38f060830411fff066fffc05fff0006cc800c7ef9f7cfbee36fde0000000360066000000000fff8003fffff001fffc03
  | 8, 15 => 0xfff0007ff8003ef1e78f3df706f01f80fc0f38f1e18f0c11fffe1e7f03c0fff00003340038f1e00f0c30ffffff800000
  | 9, 0 => 0xf8e000000000f80fe07f03f0c70e1ff0f3cfcf0f9e7cf3ec3710668335d538f1e18f0c30fffe1e7fffff00ed80000000
  | 9, 1 => 0xf80fe07f03f00000668001d500e00100080238f1e18f0c33c9ef997cca2a301fff8307ffc70c1e60f3cc300000030000
  | 9, 2 => 0xed996cca2a3f1fff8337ffc9ff99fcce2bc00e1870c3c0fffd996ffe2ac9ef997cca2ac9e0007cc800f80fe07fcbfa
  | 9, 3 => 0xfffffff3f7dd000000000000ffffffe0c20800000070f3cc00edf9ecca3bc70e1e73f7dd000d9960c22afe0fe07f33f0
  | 9, 4 => 0x335d5f7fffffffffffffffe7ffffc060000003000ff10007f3400f800006c0000fffe7e7fffdcfff1e1800000
  | 9, 5 => 0xfff8003ccffffffff37f53effff8f3ffffe1fe6ff03f0fffc187ffe08061006800000f71e6073f7d0c7ef807cfbe0
  | 9, 6 => 0xc7001e70f00cf61e66800000ffffff8f3df700e00060c000f8fff9ffcffbf71e7ef0f3ccf70e7e73f3dc361e7e8337dd
  | 9, 7 => 0xcff0007cfc000000007ffe2a07f0006cfc00fe12669335d5fffffff0f3ccf8ffe18f0c333610668337fffeffffffcbfa
  | 9, 8 => 0x60001c4f8f1e1ff0c33f80fe01301d007f01e00fc0cfff1e18f0c33fffe187fffc8fffffffc02203610060031c4
  | 9, 9 => 0xfff0007cc80000000000000036100063f4003610060335c43010608335d538f1e1efcc33000000000000fe1066800000
  | 9, 10 => 0xc1860c208000c186cca2ac70e1e7fffccfffffffcfbeefff0000f0c00feffffffffff38f1e18c0822f8eff97fcbfa
  | 9, 11 => 0xf71e7ef337d5fffffffccbea0000000c0822f80fe07f0ff3fffc1e7fffccfff0007ffc00fffe7effffdd000c18000000
  | 9, 12 => 0x3610007ffc00ffffffffc3f8fffd997ffffffff0197ffc0afffffffcf800ffff9f7fffeec9e3811c0822fe0fe67f33f4
  | 9, 13 => 0xff0ffe7fc3f8ffffe07ffe20fe1000000000c7ef997cfbea000d99000000c9ee187cca08c7ed9970f000c000007c0000
  | 9, 14 => 0x3610668335d5f71e7ef3f7cc060006000000000c187fffff000d806002000002600001d0c70ffff0f3ccffefff7f03f0
  | 9, 15 => 0xf80fe00003f0ffffffffc800ffffff80ffff000c1870f3ccff1266fffffff8efe17f0bf200000000022afffd996cca2a
  | 10, 0 => 0xed997fcbfa0002669335d5fff0007ffdd5fff2067ffdc4c9ef997fce3bfe1fe6ffffffc0ed997cca2a36fdffef37f5
  | 10, 1 => 0x600060031c4f8eff97fc3f800000000000006ed996cfa2a300060030000ff1e66f337d5f71e1e73f7ccc00e18000000
  | 10, 2 => 0xfff1817ffc22c80f800000003810608000000000001335d5fffd997ffe08000000133400000c186cc2083000600301d0
  | 10, 3 => 0x36000003300038f3e78f0df7ff12669031c400e00000c800fffd997ffe2a3ef1e18f3c33f9eff97fffff01e0197cca2a
  | 10, 4 => 0xec186cca080600060031c4361000033400fe1d807f3620c70e067033c4000fff9337ff07ffff800000c70e1e600200
  | 10, 5 => 0xfef066fffdd5ff10669335d506000670f3ccf71e7ef0f3cc0000007f0000060fff8033ff36f066ecc8000600060335d5
  | 10, 6 => 0x7f00000000000000000000f30fdf9efce3bffffffeffe2a3610668335d5fff01f80fc0f00000003340000efffffffff
  | 10, 7 => 0x38fde1ef0e3300000000f00c00000000000036fdffffffffff0ffe0331d4f80fff800000f71e1e033400fffffffcfa2a
  | 10, 8 => 0xc80f807f03f0ff1fff80000036fd996cca2afe0fe6000000ffffffffcbfa361de6ec022000e0196cc80affffffff03c0
  | 10, 9 => 0xc7000070f3ccfff0007fffccfffffffffffff80260000000ffff9f7cfbeefffdffeffffff9fff9fffffffffe1e7ffdc4
  | 10, 10 => 0xfff07ffffddf300060000000fffd9ffffe2f08f1818c0c23c600067031c400ef9f6ccbeefffc1860c208000e000003c0
  | 10, 11 => 0x3600600331d0fffffffffffffffffff000000000000335d5ffffffffffff3610000335c0ffffe6fffff50001ff80003f
  | 10, 12 => 0xff12669335d5f7fffff0f3cc0000000001d5fff066fffdd50000000000000000000c0822feffe6fffff5fffd80000000
  | 10, 13 => 0xfffffff0c208060006003004fffd997ffc00fffff87ffff8ffefff7fcbfa06100680340500ed996cc22800f001800000
  | 10, 14 => 0x3ff1ff800000f8eff97fcbf0361fe68337f5c9ef997fffff00ed996cca203612668335d5000e1e60c3ccfffffffffdc4
  | 10, 15 => 0xff0fe67f33f40001800c0020fe1fe6ef37f5fff01ffffc00ff12669337ffc70e1e70f3c0f80fffffffff000ff980023b
  | 11, 0 => 0xc80200100000ff1ffff3f7ff0010008004010000007cc8003800000f0000c7ee1f70fbce0000668335d5fffffffffe3f
  | 11, 1 => 0xffffff8003f0f7efff7ffbfef9fff9ffcffb38f1810f0c22cfef9f7cca2a000000000000301060800000fffffffffc0f
  | 11, 2 => 0x3010608305d1fffffe7ffff0f9eff97fcbfa07ffffffffff0000001f3df7000c00600200fffffffffffffff3ff9ffdff
  | 11, 3 => 0xc00000000000c702061031c4ff0ffe7ff3f0ff1ffe7ff7fcc9e0007cc800f71e7ef3f40000001f8003ff3000000301c0
  | 11, 4 => 0xc80f807c0220c9ed997cca2a000c00000000fffffffff7fdfffffffccbff000d9900022ac9ef997cca2affff997ffe2a
  | 11, 5 => 0xfe0ffe7ff3fc00edffeccbff0000000000003610668335d5ff1000000000fffffffffdd5060c066033c4c7ee1e70f3cc
  | 11, 6 => 0x7f01f80fdcfc9ef997cc8003610668335d5ff1000133400f7fe7ff3ffdfffffff9335d537107e83f5ddfffffffffff5
  | 11, 7 => 0x37fdffefffff0100000000000000000001d5ffffffe00200fff066ffffff000c00600200c0ee007ccbc0ffffffffffc0
  | 11, 8 => 0x6100680340536fdffeffe2afefdfffffffffe1fe6ff37f500e0006cca2afe12669335d500ed996ccbffc7ed996cca2a
  | 11, 9 => 0x36106683341536edff6ffbfefffffffffffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1483 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1483 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1483 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1483 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 3000009 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 3000009 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 3000009 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 3000009 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 3000009 zs symsG zs (hk 3000009 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 3000009 ys h symsG ys (hk 3000009 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 3000009 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 631 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 624 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 631 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304))))) (range_split (range_split (range_split (range_split z5_320 z5_336) (range_split z5_352 (range_split z5_368 z5_384))) (range_split (range_split z5_400 z5_416) (range_split z5_432 (range_split z5_448 z5_464)))) (range_split (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544))) (range_split (range_split z5_560 z5_576) (range_split z5_592 (range_split z5_608 z5_624))))))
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
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2416 : ∀ i, 2416 ≤ i → i < 2420 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 2416 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2420 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592)))))) (range_split (range_split (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736)))) (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))) (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))))) (range_split (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))) (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 (range_split z6_1184 z6_1200))))))) (range_split (range_split (range_split (range_split (range_split (range_split z6_1216 z6_1232) (range_split z6_1248 z6_1264)) (range_split (range_split z6_1280 z6_1296) (range_split z6_1312 (range_split z6_1328 z6_1344)))) (range_split (range_split (range_split z6_1360 z6_1376) (range_split z6_1392 (range_split z6_1408 z6_1424))) (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 (range_split z6_1488 z6_1504))))) (range_split (range_split (range_split (range_split z6_1520 z6_1536) (range_split z6_1552 z6_1568)) (range_split (range_split z6_1584 z6_1600) (range_split z6_1616 (range_split z6_1632 z6_1648)))) (range_split (range_split (range_split z6_1664 z6_1680) (range_split z6_1696 (range_split z6_1712 z6_1728))) (range_split (range_split z6_1744 z6_1760) (range_split z6_1776 (range_split z6_1792 z6_1808)))))) (range_split (range_split (range_split (range_split (range_split z6_1824 z6_1840) (range_split z6_1856 z6_1872)) (range_split (range_split z6_1888 z6_1904) (range_split z6_1920 (range_split z6_1936 z6_1952)))) (range_split (range_split (range_split z6_1968 z6_1984) (range_split z6_2000 (range_split z6_2016 z6_2032))) (range_split (range_split z6_2048 z6_2064) (range_split z6_2080 (range_split z6_2096 z6_2112))))) (range_split (range_split (range_split (range_split z6_2128 z6_2144) (range_split z6_2160 z6_2176)) (range_split (range_split z6_2192 z6_2208) (range_split z6_2224 (range_split z6_2240 z6_2256)))) (range_split (range_split (range_split z6_2272 z6_2288) (range_split z6_2304 (range_split z6_2320 z6_2336))) (range_split (range_split z6_2352 z6_2368) (range_split z6_2384 (range_split z6_2400 z6_2416))))))))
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
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2315 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 2304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2315 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 (range_split z7_1408 z7_1424))))) (range_split (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))) (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 (range_split z7_1696 z7_1712)))))) (range_split (range_split (range_split (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)) (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 (range_split z7_1840 z7_1856)))) (range_split (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920)) (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 (range_split z7_1984 z7_2000))))) (range_split (range_split (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 z7_2064)) (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 (range_split z7_2128 z7_2144)))) (range_split (range_split (range_split z7_2160 z7_2176) (range_split z7_2192 (range_split z7_2208 z7_2224))) (range_split (range_split z7_2240 z7_2256) (range_split z7_2272 (range_split z7_2288 z7_2304))))))))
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
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 381 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 368 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 381 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 15 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (1384671580519888759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_95732__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_95732__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (25542682271989145066946956347961735031 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.not, [17]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def f0 (x : Fin 7 → Bool) : Bool := (25542682271989145066946956347961735031 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (1384671580519888759 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_95732__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_95732__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 false 10
    ⟨fun i => (13 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x false)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_95732__k12_aux
theorem PEqualNP.Outside.V_meta_95732__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25542682271989145066946956347961735031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25542682271989145066946956347961735031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_95732__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_95732__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
