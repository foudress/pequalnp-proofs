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

namespace PEqualNP.Outside.V_meta_113329__k12_aux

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

end PEqualNP.Outside.V_meta_113329__k12_aux

namespace PEqualNP.Outside.V_meta_113329__k12_aux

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

end PEqualNP.Outside.V_meta_113329__k12_aux

namespace PEqualNP.Outside.V_meta_113329__k12_aux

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

end PEqualNP.Outside.V_meta_113329__k12_aux

namespace PEqualNP.Outside.V_meta_113329__k12_aux.PermInputs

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

end PEqualNP.Outside.V_meta_113329__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_113329__k12_aux.TableSearch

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

end PEqualNP.Outside.V_meta_113329__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_113329__k12_aux.BaseMask_aux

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

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xffc0c000ffc0c000ffc0c000ffc0c000ffc0c000ffc0c000ffc0c000ffc0c000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfff0fff0c000c000fff0fff0c000c000fff0fff0c000c000fff0fff0c000c000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff0ff000000fffffff0ff000000fffffff0ff000000fffffff0ff000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xff88ff8888008800ff88ff8888008800ff88ff8888008800ff88ff8888008800
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffff0f0a0a00000fffff0f0a0a00000fffff0f0a0a00000fffff0f0a0a00000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfffff0f0c0c00000fffff0f0c0c00000fffff0f0c0c00000fffff0f0c0c00000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xffe0c800ffe0c800ffe0c800ffe0c800ffe0c800ffe0c800ffe0c800ffe0c800
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfff8fff8c800c800fff8fff8c800c800fff8fff8c800c800fff8fff8c800c800
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfffff8f8e0e00000fffff8f8e0e00000fffff8f8e0e00000fffff8f8e0e00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffff88ff008800ffffff88ff008800ffffff88ff008800ffffff88ff008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffffff0ffa00000fffffff0ffa00000fffffff0ffa00000fffffff0ffa00000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffff0ffc0c000fffffff0ffc0c000fffffff0ffc0c000fffffff0ffc0c000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffff8ffe0c800fffffff8ffe0c800fffffff8ffe0c800fffffff8ffe0c800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_56
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (16, 24), (16, 48), (32, 40), (32, 48)]
def r1sG : List Nat := [8, 8, 16, 16, 32, 32]
def r2sG : List Nat := [24, 40, 24, 48, 40, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [17627085809688]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040404000000020200000202000100010001000100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_56 == dom_56) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 4 := S_56.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (8, 24), (10, 14), (10, 26), (12, 14), (12, 28), (16, 24), (18, 22), (18, 26), (20, 22), (20, 28)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 16, 18, 18, 20, 20]
def r2sG : List Nat := [14, 22, 24, 14, 26, 14, 28, 24, 22, 26, 22, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [19834261081624]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x15927b75
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050508888888955540002a802a8040404040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331bf8007c003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bfd6afd52b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

namespace S_46
def pairsG : List (Nat × Nat) := [(4, 36), (6, 14), (6, 38), (8, 40), (10, 14), (10, 42), (12, 14), (12, 44), (32, 36), (32, 40), (34, 38), (34, 42)]
def r1sG : List Nat := [4, 6, 6, 8, 10, 10, 12, 12, 32, 32, 34, 34]
def r2sG : List Nat := [36, 14, 38, 40, 14, 42, 14, 44, 36, 40, 38, 42]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37409333848100, 37426446607400]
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
  | 0, 0 => 0xf000f80c7c36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfadafa5d7c76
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 32, 36)] (by decide +kernel) (by decide +kernel) low_56

def isoMv_43 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

def isoMv_53 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46

def isoMv_54 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 11), (5, 21), (6, 14), (6, 22), (7, 15), (7, 23), (8, 24), (9, 11), (9, 25), (10, 11), (10, 14), (10, 26), (12, 14), (12, 28), (13, 15), (13, 29), (16, 24), (17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 21), (20, 22), (20, 28)]
def r1sG : List Nat := [3, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 10, 12, 12, 13, 13, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20]
def r2sG : List Nat := [11, 21, 14, 22, 15, 23, 24, 11, 25, 11, 14, 26, 14, 28, 15, 29, 24, 21, 25, 22, 26, 23, 27, 21, 22, 28]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [11025501195022, 22020465825813, 11051287844107, 20946674322968, 20920954394645, 11077057583115, 22046185949976]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 20
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbbbd41cb
  | 5, 0 => 0xce52c4facd39c9f0bf55ea1ab41bdfa3a9e727018b2aac9d7f95d5886efe5e576aba946b5e2e0e30599be9b252b9fb64526e3f6d4f673110472e25f7466d415d2515df971302018509ec53e708669b7e
  | 6, 0 => 0xd5d7a2cec3e14ac6b41bdfa3aacb8ff09dcd98c6974979bd62f72036599be9b2564c9356258c480e1f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccf0f0f0f0cccccc00aaaaaaaaffff0000ff00ff00c0c0c0c0a8a8a8a8
  | 0, 1 => 0x55555555ffffcccccccc0000e0e0e0e00f0f0f0f00ff00ffffaaaaaafaaafaaa
  | 0, 2 => 0xf0f00000ff00cc000000ffffeaeaeaeaccc0ccc033333333fcfcfcfcffcccccc
  | 0, 3 => 0xcc00cc00ffccffcceeeeeeeeffaaffaafff0fff0ffffff00ff000000fffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x118efaa8ec63914c722aaa311a875188d3228cc49294623916a31442451c046228c477ad5c23348a3130e4519c8b528d2231d462418ea3118a45
  | 5, 0, 1 => 0xd64c7228c4492d702b9c8a231c955
  | 6, 0, 0 => 0x18b2639186231c246008c7255743118e46188c7f91862898e46188c725580311c8b5188c722d87e118e4600c4639146231da4600c463bd462374e461f04639187b118e46
  | 7, 0, 0 => 0x3118e45
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e038f780f03e1e0380066c1b3ffc000000ffc000000f060c033
  | 0, 1 => 0xe64f933ff0e3d1e0000000c03e1fc3f07ff003f19b06cc66f1b3
  | 0, 2 => 0xe000000000e00003fffc66c1bf00038f387f1c2fe3f8fc780e3d
  | 0, 3 => 0x380078fffd1fb3efc66fff3e03fffbffffc00000003fff03e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e17af7aaf43e5e17af4e6c3b3ffea5aa55ffd54a150f0e2c2b3
  | 0, 1 => 0xc64f133ffffff5e020a1aad43e1542f05aa002abdfafcee6f7b7
  | 0, 2 => 0xeaa80aa55ffd50015a55eed7bf5e17af687a142febfaff7dfffd
  | 0, 3 => 0x1417a577dfffd7fb7efef7fff7fffffffffffff956a503fffd7e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 32 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 32 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 32 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 32 then wireAt i else 0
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
  | 4 => 1
  | 5 => 7
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x17fb7273
  | 5, 0 => 0xc2e94eae989ce8d77f482aa1433f09701f16380d14e17f6b004cc024
  | 6, 0 => 0xb762f0af34b0cb8f202fbf56
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 15 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x7f
  | 6, 0 => 0x7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (4, 36), (5, 37), (6, 14), (6, 38), (7, 15), (7, 39), (8, 40), (9, 11), (9, 41), (10, 11), (10, 14), (10, 42), (12, 14), (12, 44), (13, 15), (13, 45), (32, 36), (32, 40), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (34, 42)]
def r1sG : List Nat := [3, 3, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 10, 12, 12, 13, 13, 32, 32, 33, 33, 33, 34, 34, 34]
def r2sG : List Nat := [11, 35, 36, 37, 14, 38, 15, 39, 40, 11, 41, 11, 14, 42, 14, 44, 15, 45, 36, 40, 35, 37, 41, 35, 38, 42]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [37409333848100, 36314167321635, 36339888819748, 36339838028584]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xddfd62dfd975ad847bde9db2
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ffcccc0000cccc00000000ffffffff00000000ff000000ff00f0f00000f0f0aaaa0000aaaa333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1163d5ac6ac6885
  | 6, 0, 0 => 0x46b15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff003ff8038f300ffffffc000000ffc0003c0fc1cc1b2c7fc70c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d002bb917af30056947fea5ae92ffd4527d0fc3cc3b2c6e850c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcec1e1d5ccf4fef0499cf9b33b576e79058fe465
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 35), (4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (16, 48), (17, 21), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 21), (20, 22), (20, 52), (32, 36), (32, 48), (33, 35), (33, 37), (33, 49), (34, 35), (34, 38), (34, 50)]
def r1sG : List Nat := [3, 4, 5, 5, 6, 6, 7, 7, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 32, 32, 33, 33, 33, 34, 34, 34]
def r2sG : List Nat := [35, 36, 21, 37, 22, 38, 23, 39, 48, 21, 49, 22, 50, 23, 51, 21, 22, 52, 36, 48, 35, 37, 49, 35, 38, 50]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [36365606921264, 37525466256675, 37413780271140, 20921342501909, 36305679619620]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 12
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbfb70f65a52812d9a0dd3c667e36a1b879d197a068111a2b3e5066412ce3c59927b801ee2352f7d615f2d63e156d9845
  | 6, 0 => 0xd8f9f269bef1a836a5e2e6eba3f876e682092a6e55bbd1f427b801ee2352f7d61249c6e811927a610893e0840322b61c003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ffff00f000ff0000cc00cc00cc00ccff00ff00000000ff000000ff0000fc00fc00cc00ccf000f000f000f0aa00aa00aa00aa
  | 0, 1 => 0xf0000000f000000f000f000f000f5500550055005533003300330033ff00ff00f000f0f000f000000000ff000000f0000000000000ff00ff
  | 0, 2 => 0xff00ff00cc00ccee00ee00ee00eeff00aa00ff00aaff00f000ff00f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x241e50284a03a1485038ea3095a85204ad3a90616b15635140a4484a05184a042902501d4860940a4188205
  | 6, 0, 0 => 0x264184a0624061281804184a0520c322818830a8a0620c250218030940850102501d483094076010610314830bca0659061281891184a06
  | 7, 0, 0 => 0x4184a05
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff003fc03ff00e01e3c7fc000000ffc038078f100e03f87066cd
  | 0, 1 => 0xe0003fc7f01e3e64c87f870effe03f800000000e000003ffff
  | 0, 2 => 0xff1e3c7f07efd1cfff3403fffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d002af6ffffee45e3c7fe55ab92ffd53b778fb49eabf8f0e6cd
  | 0, 1 => 0xea952d85501c3c64c86e870effffffd2600aa92ffd5001aa54
  | 0, 2 => 0xffdf7eff1fefdbefff776ffffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 5 => 7
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb56438df531d366d816ea88c311927a610cb0f0eb046f0bf6
  | 6, 0 => 0x6e2182753ed527902932dee30ed4e76f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x15
  | 6, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 10, 11), (0xc0c0c0c0c0c0c0c, 9, 11)] (by decide +kernel) (by decide +kernel) low_56

namespace S_61
def pairsG : List (Nat × Nat) := [(4, 36), (5, 21), (5, 37), (8, 24), (8, 40), (9, 25), (9, 41), (12, 28), (12, 44), (13, 29), (13, 45), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (20, 21), (20, 28), (20, 52), (32, 36), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [4, 5, 5, 8, 8, 9, 9, 12, 12, 13, 13, 16, 16, 17, 17, 17, 20, 20, 20, 32, 32, 32, 33, 33, 33]
def r2sG : List Nat := [36, 21, 37, 24, 40, 25, 41, 28, 44, 29, 45, 24, 48, 21, 25, 49, 21, 28, 52, 36, 40, 48, 37, 41, 49]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [18730909181976, 36340004892708, 36340056201256, 22042329032984, 36357118629936, 18748089050133, 36370069663780]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x788d0285782e51cd59e2dc9a
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000ccce22222222222222200000000cccccccf333333322222222cccccccc00000003333000033330000cc00cc00cc00cc03030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc8dd511aac6885
  | 6, 0, 0 => 0x34465
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc03fff0399980ffffff8e666fc000001fe000000ff0070787
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6c02aaf07999806d555fdf777fe4aaac9feaa9249ff04f2787
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x625a9f31
  | 5, 0 => 0xe3c1d732e335c3d376e6845d702d2e8e653667d830ead9671e3ea0381269e6c3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x8999
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 36), (6, 14), (6, 22), (6, 38), (8, 24), (8, 40), (10, 14), (10, 26), (10, 42), (12, 14), (12, 28), (12, 44), (16, 24), (16, 48), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (32, 36), (32, 40), (32, 48), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [4, 6, 6, 6, 8, 8, 10, 10, 10, 12, 12, 12, 16, 16, 18, 18, 18, 20, 20, 20, 32, 32, 32, 34, 34, 34]
def r2sG : List Nat := [36, 14, 22, 38, 24, 40, 14, 26, 42, 14, 28, 44, 24, 48, 22, 26, 50, 22, 28, 52, 36, 40, 48, 38, 42, 50]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [22041874271768, 37409333848100, 19834732554264, 37460806870064, 13220246329358, 22016204609558, 37469598134308, 37426446607400, 37435103651876]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 16
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x628605f8
  | 5, 0 => 0xf2824b78ee985e4a93787a548af176717a22398a66963e93639473e55520dbb954e17f714a70dfc04a435da241d6732731c95a622942567f226651e717b655ee
  | 6, 0 => 0xd1229a47b88e7d9fa92b75249e7b792b9c0899407d4cefea7d2307bf55efed5e1a3d9d911a38d8140c99170a02274ca801faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa0141414141414141408888888888888888000555500005555aaaaaaaa0000000155540001555400028282828202020200055005500550055
  | 0, 1 => 0xaaaaa0a0aaaaa0a00000000044444446aaaaaaaa22222225555550055555500808080808080808000000001555555562222222222222220505050505050505
  | 0, 2 => 0xaaaa8888aaaa88895555555555540002aaaaaaaa82828285555555540404040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x34623a1410188e6500cc901140311960500de23ad40311cce5034623014023a50a500062385002398aa50346238546c11ccb601cc92294023996a500ce9411403398a45
  | 6, 0, 0 => 0x6c11cc96008e64a940311d28500c4731547311cc9600c4732d64311cc96034623994031192051bc4732580311cc9588c473259a311cc96
  | 7, 0, 0 => 0x311cc95
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 34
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
  | 0, 0 => 0x3fc00e0e0f1f8f8c7f00ffffc000000ff000000003bfff00f
  | 0, 1 => 0x3ff83c0e3e31fc707380ffff000000380fffffe07073bf1f1f0
  | 0, 2 => 0xe3fc73bfff000ff8383ff0000e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4927fc89e4e4f1f0f0c5b00b6bfe4a4a64ff494269293edb600d
  | 0, 1 => 0xb7ffb7c041410fefafbf6ffff6209093806d6d6e0f0f3b61b1b0
  | 0, 2 => 0xf3fdf7bfffdbdffdbdbffb6b6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 4 => 4
  | 5 => 27
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xddff199654e17f7121cd398b00d6e606
  | 5, 0 => 0xf18e07f4e276f2b0db1c1704bcda4e93b88e7d9fac60d47ba92b7524a0d445b49e7b792b98532ea0962bac2b915cd87788253e4f7d4cefea67a4e7bf65abf6db590afd4355efed5e4c93db9b3b0dd7452bb6e2481a3d9d9119df4e040d4f12330c99170a01e553f300ec874e
  | 6, 0 => 0xf9219bcdf438b0ceef945754b9f5ec8ea4e5cfac8159b529616ad6cd4a8681083ee011902957f7c720b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000030000100400000084100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x488
  | 5, 0 => 0xec8e1921a6429c2e9b19
  | 6, 0 => 0x72176c32d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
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

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (4, 36), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 11), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (10, 42), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (20, 28), (20, 52), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [3, 3, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 10, 12, 12, 12, 13, 13, 13, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34]
def r2sG : List Nat := [11, 35, 36, 21, 37, 14, 22, 38, 15, 23, 39, 24, 40, 11, 25, 41, 11, 14, 26, 42, 14, 28, 44, 15, 29, 45, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 21, 22, 28, 52, 36, 40, 48, 35, 37, 41, 49, 35, 38, 42, 50]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [20946674322200, 37465336652835, 36314167321635, 22020465825813, 36314268708900, 11034107974923, 18730909181976, 36339886991396, 11025754235659, 22020516157462, 36370103218212, 22041890982680, 20946892494859, 11077057583115, 20921342501909, 14324271884299, 37413628618787, 36340056201256, 35236232762660, 36365606921264, 14349704760856]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 26
  | 6 => 327
  | 7 => 1167
  | 8 => 437
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe5a4c17fe091044f0b89d84e32d1cd0e1e2ea60d3943ea6b82de2c2b0ea1728a087fc9b9c6489df99a736069929b0f691a3b17291262c628db91124813a3cb377cb72c477c0c6b557341b4c534e83744ca73ebc40d48d763e4c59f33648d55f2f85125b27818dc7
  | 6, 0 => 0x32eec14b3249868e3184a8822eff5d632e9bfc242ce520b52c62e6d52c3c61902bedc5d12b8182302a92dddf29a8454229635a19288899a127ebe27626fbd8cf234953f3224ce9a42215f9ef21a84b1b2077a7181eb2532d1e5d01b71e3308ee1e06cafd1de8a87b1d11b6e41bea85751a755d051a74b7471a12755b19a4c6871874228417a6f54816597d23160346691493f6ed13c8854911274d23110d2633110c790110fabdeb10f67c010efd143c0dff82120df470e70de1bbc50d70a1550d213aee0cf0b81f0ca3b5de0bc500b50bb2b8d709924eb00965284b08be136e076aee61067eff1d06071a81060264ef054e9db303b34bc003b31754021246c7
  | 6, 1 => 0x68791b12677fee30665c0eb166427f5765de5ea664f445b464b228f864937611648d80af637dd59061df918e611a421a60fbb544601209005f3c4d2a5f31b6b85e95ea395c89fc1b5c7f4cfb5b49d8815a85c6545975d7c8584d05f35738c896564852af5603a3dc52f37d1250974e524fc732c24fa6b3264f6b3f0c4d461be34c9ca0254c73adc54c58a61e4b75e4614a930f0f48abebed47c3ae2e4769f79e470e438e46cbc3c2468d23fb456247554542974f44ced9c6439cf8a643978ba242d9c05342031b55408e166f3f7e6b503d6089e83d1223dd3d08f82f3b94070e3afdbb48388a91db387a9dbf37aa7844351e06e5350e9f49341817f232fc7e7c
  | 6, 2 => 0x9af18e7a999f470a98f04cfc974d80b696053d6d94c75a879391693f933cb471924b4ad0915b644d906e3c918ee932258e8bee0d8e4705ed8d42e7fa8d3ea8b88d37f1918d0a8e208bb443a78b8de4ab8b6914fc8b392fdd8b21deee8a47c63c8a4259388940369f8892e0518874d7d5886ab7fd884d58cb878e82d68728d942855998d284bd9508833bb76a831e5a5a8272df24823ed4a47ffa985c7f04dc867e65bf5d7d8764d97d56143e7ce152ef7c2cfebf7b3832d67ae169ca7a7c125578c7d28f782415f176ba363f75a42cb47582213274297a2b72ae08b57183152c716db0df70c44dfb703777bb7020915d6da0a8206d6870fb6ba22ebc689eda76
  | 6, 3 => 0xc947d362c91e7a09c8ef92b9c8245490c768a431c743236cc5d5c5dec4b29c91c3573493c2953df6c24bb30ac1444ecec0cd3770c05fca4bbfcb1098bf93ae51bf651f9dbdd2414abd9eb14abc371945bb53afffba04a7adb97da0ceb87fba90b82e936eb64ab510b5cb4dddb4458a1bb1e00d35b1c65edbb17a1c3ab0d85930afb3ade7ae9485beae599283ae4c15e2ae47307cae0f20a9acd3d68dac420587abf2ec2cab330c29ab04f76aaa6ea393a9f946afa989727fa85d3337a7cf13d7a683fe8fa6508615a5c1ad00a4f02879a37e9dcfa36854a0a32a1a91a2ff1743a26b1effa1ffa129a0f3d1909f4667b09d24fef49d13f6189cb770629b9c201e
  | 6, 4 => 0xf756f1f9f5c25693f5a0b63ef524d58ef50e8f61f4274364f41cec82f3bcd58af1bfa95eef44e89dee3860b9ed2150faec54ce04ec23bed0ebd05985ebb7b1d0eb9cda82eacb55fbe9bc24cae90ab517e8dca058e74c990fe717e500e6fdcaffe634dc25e61ea7a8e5219532e51cfaece4cca1b0e39955eee283b555e1e7b7d0e050658adfe6ba8fdf7a748cdf3a5626de12dc87dd1e109edd197658dd0213f2dcf50e73dc3acc6ddc008c2edbcd1d99dab08f00d73691cfd6be0cc0d60f57f3d4fe8f5ed35d9348d2656227d1df7322d18f7129d169122dd0fb6d0dd0bc9dfad027d924d022f3becf330d3bcf0461aacec1f621ce1dc8c9ca98c28ac9dbee8e
  | 6, 5 => 0xfedd779bfe5516a2fa0ec233f9a87e98f94c4774f8d39dbaf8ae5942
  | 7, 0 => 0xd2f75e70d1a20270d16ec7b0cfdf2310cf96de80cd48c5c0cd3e9650c3025590c2d1daa0c1b94cd0bd00f4f0b32932f0b0ab8450af1588d0ae4e73e0ad79ab60a69d33f0a5db90d0a5a90450a3643350a2e15390a200d4a09a425d009917c47097f4255095537f90945fced08d775d308c04d1d086df8bb08359101083381a508198c9907d5316f078c515207885541075f54fb070b6e2706d1977a06b6b95906a471e50620bd3c05ee8e6e05c54fb805b2eac505ab6a7705a7c7630583d11105406a460532d237050cdc2204d064d10474d6a103f5a31803e8417903a0a63e025a201d01dfe0b3015f40100146f41c00fe21ef00e24e8900c69bbc00252651
  | 7, 1 => 0x18b26e2218917f941877b407182077a4181b6ec818086f5217e17fa417dadb2a17803e9d1747ce40173ca74e171bcf5d1714a0de16e3f63b16a0d74d1601e6a6159e41e5157fbb2e15653d6814d1b9a3149a4ea1146dd67814611ae11425a52614093d3813fda56313deb8c613ac2e7a138b29e313602ce51357233a133bd6551332ca01132f6d1512ed65f812d4145e12cb0a321288b0461229b727122391de11a747891182c6e91158bc8d112ec5f5108dfb001082e40b10391595101cf3101008ac790fcf05c80f5e8c8c0f4449ac0ef2837c0eeac9300e9b4d760e5684bd0e499dbe0e1717010df46e470dea00600de1f81f0de050250db766cd0daeef0b
  | 7, 2 => 0x26de0b2926c65b7f26b7a5be26723f67265099e32608ac4425fd7cc625fb5ca025e12f4125bbaabe255eaa50252f45e325263a5924fc8f46246a0b8a23efb98523b0b507237b121b22edaba222a39c5a227289a0222383cc21f40ce02176a61621701c68216cd56f21615074213b82992116a4f620d9601d20d1d0a420814bc42013111e1fde5fbe1fd8901f1f020d2d1eb4212a1eb1f0a11e4d154f1df5c4f81de93ccb1de8a87b1daf8ff81d64beba1cbc6c011c9476741c6686f61b6db4001b5aa7ce1b50f3c41b13bb7c1ae554351a6bf0781a67ed6b1a4bbb1519f1274919bfab7f19729319196c97d419324a89191d96921907eea11904587318f7b2bb
  | 7, 3 => 0x3861051337c82cde378a07dd374100aa3722316636d1397b36c90eb03622fc1e3620a03035d968a5358231293532e67c34f2ac5c34824e4b34647388345d49fb341c5d503403b3df339a4d6d338b14573344a17a333fecef32f5b1f63272440c318e383a311656bb310838fd30f8fd8130f12200306caa7b304ed915304cf6a4303247ff302f8f99302c87ea30228a362f2f3f132f03ee1d2ed106232e1f778a2dd5e4112d7eac952d4ca52a2d1e106a2d0b08af2cf7a5b62cc994be2cbfb75d2cafca952c60eef42c002f4b2b411ce62af61e482ad101ba2a7f6c962a6bb0532a62b2842a20277c29c4b9f82920d6ee290c466227bf8f0327872db9270591c1
  | 7, 4 => 0x45750b404559780a4509761144e31715441ced8e43ff470e43f8662a43d0d33c43bdd24743b50de243a1de0c439cf8a6439a4236435368dd4340b35a432c864e42f9159c42e4851042a5c7fd4266f78e424c63d0423d3c4e4197cdb140e06b1a40d524be40a1669c403aa2ec400d5dbe3fe0c39e3fd89f2f3fcfecc43faa646c3f9f67173e2424c43e12c7723dc089333dbc044b3d71fd593d03c2b33cc314d03c7bdb083c4e2a8a3c1fe1e43b9f59253b7cf6613b22fa393ae2a9193aa0418d3a987e5d3a6372fa3a57ddc13a48df3c3a1efbbf3a046aa139f7320a3977cb6c394fcac63944bdf9393fefff3929bb1a38f9f1d038f7929f38c6211738879a07
  | 7, 5 => 0x51df53f851d54e5151ccfdab518ce16f50f4e59f50af34d550816807507c18da502eaa455008758d4ffb3acc4f968dac4f84e4414f83d5dd4f5a6fd74f0a1a614ef588884eabf50f4e162c9e4e10be834dbdc7b54dab360f4ce69ba94cd1a6274cc3be474cc0f5cc4cc021bd4cb8f4624c7f88724c64270a4c2c62d34bff6d424bd65d2f4ba07d3a4b59e9114aee95694ab096b74aac3dc34a4cbebc4a07ce474a058ddf49da573b499b5245496451b74910e1cf48f220d548eaf00048b7e8114887d5014879a973486b9cc54860daab4859eb604819470e4804f0f947d9b37e478d5981476e0a9b473a6d92472dfb7b46c5dd06463f6b224634668345d65475
  | 7, 6 => 0x601407685fced2ec5faa2c4f5f66e6445f4a5e6d5f31b6b85f16df6a5f00935f5ee45f185edf85f55e455ae35e2b0c335dfc82eb5d97f1e35d6ed9405d44ea225c8704475c7c04cf5bc6de3d5bbd4f985bb9c0fe5b6f09f15b62bd445b60eb4b5aca5d735ab8a9c85a9cf1fb5a79a54a5a757c235a5f463859d8d2e558cb110658c7185158acce97589b9a1a5874c9ef58304ff058039e4a578a7e975711b47356f51c3656dc0161565e118d563d1d9755f8209255eaa36555784b9c55590dfe5539a68b54b9eeba548cc5b55478803b5431b23f542a9fec53dc75bd538f338b535d66b7535b431e5340037452f4797452f219fd52996d675271f78f52084b2c
  | 7, 7 => 0x6d6cbf2a6ce2ddcd6c873f416c6b07056c62595d6c42b8326bee0e686bd84a996b9ca6a46b5844706af00c856ad5748f6ac5e7666aa680f36a9e81306a8773836a6356dd6a55e1356a38ec4f6a161b4269cae70769b46fdc693c5b7b69273a4168e0d73468cdc736689eda7668832f4967adb0e367a1484c67353b4c6722c01366f87fdc66c0728d66704cbc65e93dc065df9c01655c4e5a655591386539ae46652e1b4b652bc5bd64883e93645a29d464499c7663d45e7463b72ebb635ccb6462cc084362bc2e5c628c736e623567bb61f81b1561f7222a61d21e8961c7627361b265a1617a36ee616dfee3609ba3ab605c2bfe60431aed60222eeb601d50b9
  | 7, 8 => 0x7b07922d7afac6a87aa33c1d7a831aff7a5716df7a45e6c37a451b037a02aabd79ef6f1079c53e6079b4a839799ec6d37992025e79717365795984b57941415e789571ab788c2ff5786dfc59786b2020784d1d8877c666a7772d50a8765f42f57613d0ac758c4baf75885984753993f674f44fdf74aa61f17480d2477440f11773b11193737229507357c99473372e1872a62222725ce89b71faf0d171ebea7c71aaa04f7162bd457147cec7710fb16270e3dc6970d14bca70cd5ae470827fab707fa66970505dbb6fc2e2136f987e2f6f508a4a6f2eb18f6eec8df16edfe1eb6e9fdaee6e73d1506e3d60666e27620a6da404a86d939a626d7b8cdc6d72199c
  | 7, 9 => 0x8922029f89148cd38856635b87eb04ca87e29fff87b698fb875b92a98746a1cb8744881887299de48700b65a86bb989c86489b97863595e385d188c98574e552856958398515b8cd84cdc56e844071c8841371a8838cae8a831ec89d82b2a860828f2ba3827719248232e66481c08e9b81a29664817986fa816d22cc8167be348147aab0813346f9812d517a8111636880e3c6c68095723c8050a21c7fbcb9d87fb1a60d7f7cb5047f6227847f2619507f18940b7eb814087ea0af847e7ba7e07e5eb0787e1b01e17e151cff7de5e2f37d6f894a7d4a419d7d0c8cbb7cdf2d337ca027e27c7fc2207ba3efb57b98d07a7b43b31d7b38ee6a7b2ee3df7b28e447
  | 7, 10 => 0x9747c8749736985896d01321965c9589964c72dd958ffed7953aeabf953027609522500394872291940baf2d93e29c4493593a8c934ff48a93384e8a92d7306992baeec892ac8b109281b4d39274a52892646ea3925becf99247711191e1923691d7069f91b3d82e91b18ab19180cfe5917d6985912e86b9910a122a906c05739033b524901c386b8f648a5d8f4ddcde8f295bc48ecef1528eb3ee738e9106df8e64b5868e6302838e29d7d78d9225708d8b33df8d7869e68d28b2708cbb13f68c839dfd8c5fd6378c3afb688c0605448b90331e8b55b5f88b226ac38b19b7c88aa94f158a962e7d8a8e0fa58a7a9db88a5540b989cb9dc289ae061d897d0b8e
  | 7, 11 => 0xa4428a2da406231da3fac521a39c9fa5a3731f65a33be304a317fe4ba30914bca2d4e431a279624ba219d787a1c22db6a1987d1aa18ed7a9a101dc92a0be116ea0ba2447a0a58af5a093d74aa06bbb55a03a73ba9fa9c7779f9d3cf39f67cab99f320b879f219ef39eab00239e99c5e79e672afb9e5912e49e58602e9e56811f9e4ff7719e33d4ec9e21ff889e0214fd9df4f9a79de50c1f9dc5ba499daa7bcd9d7c221c9d70dda59d3e8f329c6d66999c44bee19c0945a09c029e899b9703f59b837b049b6f9ad19b6c59759a67f3379a4707359a43ff869a3d974f995d02aa993a66329938637598b9ce0b98a4197098a206619836ef2697680ef1974a5a39
  | 7, 12 => 0xb4265a72b4081b57b34fb490b34d471eb1ea3e9eb1d723d4b1a60c98b177d426b176d427b1514e89b0ec7e09b0e9a2f8b08c28c5afbbda67afb7d47aaf552038af4a1baeaf0603d3aed822e5ae7a07f8ae49084eae43e66cae16ce58adb0dd5dad5c62cbad09eef0acc344cbac6a27a0ac40fbe5ac2a5629ac08012babea6f0aab7b52adab6e4e8caab8de38aa994c0aaa82d705aa0b2f28a9faaec3a9f47719a99d0106a9925c3da9744f92a944cd73a8d0e661a87ecf47a862aa31a81eb15ba7f04528a7e07051a7c8dcf2a78974f5a76b4f4da7352dc1a7153f15a7147ac5a6d49e51a6ae84b7a6ae75daa6768364a66aaf8fa6375980a54714f0a4b7b929
  | 7, 13 => 0xc47ed87dc45b15b3c44c184fc4355a20c42db916c3f570d6c3f04a81c3ce4e45c35a978dc34137aac27a1d96c245b8f5c240546fc22b236ac1fec366c1d9b175c1a1f633c1522c87c1438dfbc10c93d2c1009540c0c020cbc0324461bfea1328bf964610bf8fc338bf1f1ad9bee9f73abeab9042be4929dbbe16890ebd5c6ceabd481cb7bcf03cf9bc878051bc5ae0bebbecc5edbbdea910bbb190d4bb49c479bb35131dbb2415dcbae435a9bac6ac71ba9c640eba535459b9fb3ed2b97b98a3b9238bb6b8b4c543b88ec8b7b848deaeb7d447e6b758a4ccb737b8cab711908ab6d59dc0b6ba5908b6468ad3b5e1844eb5b461f1b58df277b54a1540b4a6978c
  | 7, 14 => 0xd257e8b9d20b4d0fd1aafba8d1816841d16ca0bed1566dadd130e37ad10ff778d0f86a60d0ac9008d008a737cff609b7cfb93b24cf73c5f6cee27a34ce9c234ace95b829ce4058d3ce361821ce317d5ace2cf911cdc6324ccdb8e0f1cdaffc61cd58f545cd5604dbcd3ae17acd330f57cd197cd1ccaf2f41cca0f096cc5e9a47cc06253ecb8e127bcb877e07cb76685acb6cc003cb69ce5ecb50d9e6cb5012d4cb4f5e73cb349801cafc3a61cae7dc61ca546425c9fb379ac9f3d846c9791836c85246a6c7bfe43ec76ab8eac722c4afc71e4066c7183362c6da70acc6d9a3e1c6af14d6c69e7be3c6357f08c62abf24c62a8d91c5c197f6c58eebc9c4f17c22
  | 7, 15 => 0xe1410c7ae12a643fe0dc783ce0addcd6e0756c61e0448e40e00dbdb6dffb111edff6760ddfce5343df99d6a4df96d62fdf85cadedeeb28edded551a2dea768b3de9849e3de91cd35de8ede08de49630fde25f21addf7daf6dd82a33bdd22f5f6dc8e32f7dc054a56dbff3966dbc217ebdb96031edb94eee6dad4760dda868036da2fc246da03323cd9e0ee8ed9ae803cd959f241d93d87e6d91a05bad8d386a4d8961c4ad825c4b2d8078597d7dd9946d7899138d734ab98d6827ea1d5fede1cd5fe0fffd5a576d8d57fac65d57f7a4cd5220327d4f171c4d466f399d45e380ed441c802d3fcff7dd3eac63ed379eceed36d52f2d35d4250d3571d07d2b65212
  | 7, 16 => 0xf0be3d76f0b6b375f09af7c6f0857a5ff06840fef05e0487f047ce9ceff24528efa703a7ef95be8def57b8faef335fc1eebc63c2ee803053ee36c9a5ee2ae944ee28865dedf34286ed105b43ecf958ccec41d777ec268398ec20b13ceb9e1ad9eb44c916eb222eefeb1daaa6eae36aa4ead47602eabfde29ea5edef2ea18a4d3e9bfc200e9942c9ce9799f20e95e1494e943eda8e93d90ece91e319ce8eac2ede8bab8e2e8b32ee1e881f5cbe85a7ff3e7c7a543e784250ce77177a8e75621b1e6e489dbe6d3c175e6aaed47e6334511e61c5f1fe5e1b3ece542f83be46f7636e38f2d78e37f5dabe30df211e2cbffe1e2a3a791e291fc44e1d5d790e16004fe
  | 7, 17 => 0xfccb74fdfcbedbcdfc8bca0cfbfba3a5fbc1bc8dfba0aebcfb88fb78fb870272fb795988fb50f6a5fb2abd33fb16a3affaf397f8fa5d4e62fa33b007fa2b1dc8fa28cdd3fa0187f4fa00f519f9e348d9f9ad7989f9008fb6f8ec24adf8d9e37ef8d39dbaf821a1bdf7e23b98f7813a1af75cf226f75b3d8ef7568747f72ec109f7153a95f713d73ff6b5bc52f6a17f76f66671a5f642186cf635a2a4f61f6178f6071419f5ece40cf4cac546f4b303e2f47849c7f42435d0f41465ddf4081177f3dbc5eff375d4f4f3733036f34b22e2f311152cf2f55546f22de2fdf1fe0360f1e257c1f1dfc445f1bbfcddf1af66a1f17ddda3f165d328f1411580f1327997
  | 7, 18 => 0xfffea3a6ffa45b0bff945926ff58e3f3fea4321afe9be3d6fe813061fe69f639fe534461fe24198cfdf4a2a0fdf36211fdbc5e20fd676c26fd3ce5b2
  | 8, 0 => 0x1eb180c41d42c60e1d3ebfa81d291e511d0c61251c7f660e1c1a73291c1160c61b2750f31ae554351a28899f19e4b47719b15e68196939d2180f157b17c2485d179ba56817802805172371541703b38d16ed244d168319a41512820214b7efae147be17a141f8fdd140ddc3213b478a212b53745126ac74e11c9fc5911b6e00f111d5c611106cdc710eee49c10dfc44d10af5719108a262d0f970d4b0f1c517e0ecd7e060e9187990de1f81f0d4c5b2b0cd4669f0c5bdf350bedd9ed0af1fed60a9f6c030a4a180909efeca509d69a710907828d080127790790ca2a076954520700687906d33f74052b8f9904be9b5d02c7e1c601dd076b01c0cf2f00f26ece
  | 8, 1 => 0x43cc419643cb072843a4cbbe4307780a42de074341e4c453414c63494140373440b9cff83fd89f2f3ef2c9303eca17bc3d41059b3d084ce73cc117773c8ae61d3c79d3023bcc4b8e3b6b92a33a9cdd1a3a2919be386dc675382614fb376a4f6936fa74a836aa157734f9221f34bd92e334bca48e33dbc03533c0c90033ac49493357dd2732c6a5cf3265f7993263f9b831c32ec3315f0dca30c2219f30797d6f30452eee2f1583e82ea7d59d2d2b64b72c9d909e2c8c60822c8995d12ad2a9b42a5066c529ac8396292e66d928a5bcb426dddbc726c74c06268e2ccc259565192572009524f1d90e24c639ab24ba3ed622b3913a225227cd21f40ce02085ba6f
  | 8, 2 => 0x6f36b6b86ef35e706ea16f056d7b8cdc6d6ed5cb6d5d4dc16b3d020a6afb3f026ad542766952e2d9684ad96a679e3ab867360e8c6716b47365962e4f64ede01564bb1a686438425e63ff7f4763e033f763d8096f620d6f8d60f5b64260c081b76091d258608a602b5fecffb25f938c875ebd6c475bf8a09c5b8b47325b1760205a0f56b158bcfd23560409b255da7180555e780a54bb116253fb90b353ebb6ee532b31af52b2351452652dd551bfab72509f8ca3509cfade4fc5f4ae4d2e4be94d2885244cd3f7294cae6cf64c8d80f44c1021324bba97004b43cfa048a30f484716cec646f3f1d646e757da46cd9c5045d1eda144aae862449d41de43cfd022
  | 8, 3 => 0x8faa1b9f8f95124e8f66a91b8ed4acb68e3118c78d452c7b8d29a2818cac4f718c27a7848c0b847c8b9a7c8c8b607f798ac1d32889941c668969c355895dd9a188c8f8608899f1fd877f470c8726336287052ecb86ac8c48868841c185db428985b3ccb1859d96c68513d73f84fccbd184d2c17583b31a7d836a9b7e83490ab082fc9636824f20f68128f3f381127705810644fc8077f719807372d0804dee4d801c3ae37f82a65d7dd7bdf57db0481d7c3a52057ac297f57a98c0657a51c3047a076bf27985c09778e4f5a278ba6f2e779b444e76b73a4775b7bbb0759045d8752fd48173e927a173a4843a739f2b397278be2071e3fb2170e422b070227bd6
  | 8, 4 => 0xb6c414e4b6b375dab5e0fc76b5c668b8b535655eb3c7f7b0b399a266b19e29acb141b29ab0b06ff8b03b1c5faf99e6ccae08364cadcd7c31adb8d1c0ad7136f2ad1f9a1cac719787aaea7c7eaabb0592a99d0106a9536d8da8fc3611a8aceb64a888922ba7de7870a77db8c7a6bea662a64e8b36a61c3eeda558841ea54e664ba3ac4ce7a38fee89a304b735a156df12a0c6aa12a08ce91fa039bc459f574e1a9e34edaf9dc6e8679d3b975e9c4dfd449c0a3ca09bce994c9b0132a19a7f96a99a31aaa699ca9ecb97e4107297a2ad88979476b8977c745d958aec4595546bd094ea2150935864a692e1305c923c7675917f8e9790dec3a290970119906c6bd9
  | 8, 5 => 0xd6494dafd6363344d5f72ec6d5be2d13d43a869fd3bd1fd5d304bc80d2c7c583d2598addd1c37e0ed175aa0ecff609b7cedaf033ce904c00ce63f497ce16f6e3cdef810bcd52d7cdcb78c448cb694c08cb41d630cad7f953ca5896e9ca1e5d15c9d81675c98e47ffc972257ac88323f1c7abb727c66c1ee5c638f60bc634e73dc5ca4838c58557c3c5825014c5547d17c52d073fc3753fb4c2d474bfc2157f87c1ad5ec7c18ac36bc1522335c060a091c02871dec026c9e4c016ba9bbf75efa6bf1a8222be769f18be620e8cbe2c3e52bd880469bd4946fdbd15572dbb553d6fbab4727ab96ac126b940c30cb806c79fb7f96484b7794bf6b750509fb749d50a
  | 8, 6 => 0xfffdfc59ff89d50dff0a3806fdf4a2a0fc4e4806fabb6945fab21684faa3a2ccfa359d84f98cef47f92dd199f87f3071f7a272fef6b00b97f542c7dcf4da989ff42e45c1f3caa704f28c5bebf1dccc71ef2e9b0fed6973f8ece046c1ec9f0221ec4ae460eb406b8feace13c6ea5d6b67e9877a69e892c0b4e7baf5ffe72b167be68136c5e62388c3e604fcffe45de151e44b50b2e27df1c3e2760958e2182b15e1edd638dfcb65f5df0b1436de2570bcddb2f137dd44ebefdb27b5cbdaaf4034da70651bda025fd3d7cf11d9d7c3a15ed7a6873c
  | 9, 0 => 0xf9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc02871debc1d1430ba47a138b749d50ab40748eeb03b1c5fa42346308ff96af68f8b65ae77cbd18269904ec962a89ff75d017f5144efaef63ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeaeac8c8eaeac8c8ffffffff0000000000ff00ff00ff00ffff00ff00ff00ff00f0f00f0ff0f00f0fccccccccccccccccaaaaaaaaaaaaaaaa00000000ffffffff
  | 0, 1 => 0xfff0fff0fff0fff0c3c3c3c3c3c3c3c30000ffff0000ffffffeac8c8ffeac8c8eeeebbbbeeeebbbbcccc3333cccc3333ffff0000ffff0000f0f0f0f0f0f0f0f0
  | 0, 2 => 0xfff0fff0fff00000aaaa8888aaaa8888aaaabbbbaaaabbbbf0f0f0f0a0a0a0a0fff0fff0ffa0ffa0c8c8c8c8c8c8c8c80f0f0f0f0f0f0f0f5555555555555555
  | 0, 3 => 0xffffffffaaaaaaaaffffc8c8eaeac8c83333333333333333fff0fff0aaa0aaa0f0f0f0f0c0c0c0c0a8a8a8a8a8a8a8a8ffffffffff00ff00fffff0f0fffff0f0
  | 0, 4 => 0xcccc8888cccc88885454545454545454ff00ff00ff00cc00f0f0f0f0f0f0c0c0ccccccccccccccfffffffffff0f000005050555550505555f0f0f0f0e0e0e0e0
  | 0, 5 => 0xffffaaaaffaaaaaacccccdcdcccccdcdffffccccffffcccceeee0000eeee00003333333333303330eaeaeaeaeaeaeaeafafafafaeaeaeaeaffffffffeeeeeeee
  | 0, 6 => 0xf0f0f0f0f0f0c0cfffcfffcfffcfffcc0c0c0c0c0c0c0c00000333300003333afafaaaaafafaaaa5555555555505550ffeeccccffeecccc3332333233323332
  | 0, 7 => 0x1515151515151515fcfcfcfcfcfcfcfccfcfcccccfcfcccccccc0000cccc0000f0f00000f0f0000000000f0f00000f0fffffffffffff0000ffffff00ffffff00
  | 0, 8 => 0xffffffffc0c0c0c0111155551111555555555555555544440f0f0f0f0f0f0f00555544445555444400ff00ff00ff00ccccccc8c8ccccc8c8ccc8ccc8ccc8ccc8
  | 0, 9 => 0xffcc0000ffcc0000ffff0000f0f00000faeafaeafaeafaeafafafafafafafafaf0a0f0a0f0a0f0a00000000000ff00ff0000000055555555eeeeeeeeeeeeeeee
  | 0, 10 => 0x3030333330303333cccccccccccccc00aaaafafaaaaafafafffffcfcfffffcfc3737373737373737ffffaaaaffffaaaaffaa0000ffaa0000aaaa0a0aaaaa0a0a
  | 0, 11 => 0xfffff0f0fff0f0f0cccccc88cccccc88ffff0000aaaa0000ff00ff00ff00ff33cdcdcdcdcdcdcdcdaaabaaabaaabaaab000f000f000f000fccccccddccccccdd
  | 0, 12 => 0xff000000ffeeeeaaaaeeeeaaaaffe0ffe0ffe0ffe0aaaaaaaaabababab3333333333333300fafafafafaaafaaaffffffffccccccccffff0000cccc0000
  | 0, 13 => 0xcccdcccdcccdcccdf0f0f0f0f000f000fff00000fff000005555554455555544ffffaaaaeeeeaaaaffffffffeaeaeaeaeeeeeaeaeeeeeaeaffff0000ff000000
  | 0, 14 => 0xffff0f0fffff0f0f0f0f00000f0f0000f0f0f0f0f0f0f0ff5555555554545454abababababababab3232323232323232aaaaaaaaaaafaaafffeeaaaaffeeaaaa
  | 0, 15 => 0x3333332233333322000000000000ffffcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0f0f0f0f0e0e0e0eaaaaababaaaaababbbbbbbbbbbaabbaa5554555455545554
  | 1, 0 => 0x55550505555505050000ffff0000fff0aaaaaabbaaaaaabbffaaffaaffaaffaaaaaaaaaaaaaabbbbcccccccccccfcccfcccccccccdcdcdcd0303030303030303
  | 1, 1 => 0x555554545555545433333232333332325555555555555500ffff0000fff00000ccccccccccc0ccc0e0e0e0e0e0e0e0e0000000000f0fffff0000000033333333
  | 1, 2 => 0xffffcccceeeeccccf0f0f0f0f0f00000aaaaaaaaaaaaaaff0055005500550055ffff0000ffff000ffffffff0fffffff0ffffffffffaaffaaf0f0f0f0f1f1f1f1
  | 1, 3 => 0xffffffffeeeeaaaafffffffffafafafafffffffff0f0f0f00000f0f00000f0f00000cccc0000cccc3333333332323232ccccccccc8c8c8c8f0f0f0f0f0f0f3f3
  | 1, 4 => 0xfcfcf0f0fcfcf0f0ccccccccccffccffffccffccffccffccaaaaaa88aaaaaa88ffff0c0cffff0c0cf0f0a0a0f0f0a0a0fffffffffcfcfcfc0f0f0c0c0f0f0c0c
  | 1, 5 => 0xfffffffffffff0f03333333333330000ffff0000ffff3333cc88cc88cc88cc88afafafafafafafafff0fff0fff0fff0fffffffffcccc00000505050505050505
  | 1, 6 => 0xffc0ffc0ffc0ffc0ffffffffffffff00ffffc0c0ffffc0c0fffffafafffffafafffcfff0fffcfff00000fafa0000fafaffffeeeeffffeeeeffffffffffffcccc
  | 1, 7 => 0xaaaaa8a8aaaaa8a8ffffffffffeeffee0000ffff0000ff00333330303333303000330033003300333330333033303330aaa8aaa8aaa8aaa83333000033330000
  | 1, 8 => 0x3333333330303030fffffffffffcfffc00000000000000ffff30ff30ff30ff30ccccfcfcccccfcfcfffafffafffafffa3333333333003300ffffffffffccffcc
  | 1, 9 => 0xf0f0f0f0f0f0f000ffff0000ffff0f0ffffffffffcfcccccfffffffff0f0f000fcfcccccfcfcccccfff0ff00fff0ff00ffffffffffffffaafffffffff0a0f0a0
  | 1, 10 => 0xffffccccffcccccc0000fff00000fff0aaaaaaaaaaa0aaa0ffeeffeeffeeffee000000000f0f0f0fffffffff303030301111111111111111ffffffff0c0c0c0c
  | 1, 11 => 0xffffeaeaffffeaea0f0f0f000f0f0f00f0f0fcfcf0f0fcfcff00ff33ff00ff3300000000050505050000ffff0000f0f0fffffffffffffff0ffffffccffffffcc
  | 1, 12 => 0xf0f0a0a0f0f0a0a0000fcfc0000fcfcff00ffccff00ffccfffffffffffafffafafaaaaafafaaaaaffffffff33330000f0f0f000f0f0f000fff0fff0ccc0ccc0
  | 1, 13 => 0xff0cff0cff0cff0cfffffffffcfcf0f00000000000003333fff0ffa0fff0ffa0000000003333ffff0f0f0f0f0f000f00cccccccc88888888ffffffaaffffffaa
  | 1, 14 => 0x555500005555aaaaaaaaaaaaaa00ffeaffeaffeaffea0000000000330033ccccc0c0ccccc0c0ccccccccccccffff00000000000f000f0003000300030003
  | 1, 15 => 0x33000000330f0f0f0f0a0a0a0aaaaaeeeeaaaaeeeefffffefefffffefeccccccccc0c0c0c00000000000005555aaaaaaaaaaaa8888cccccc00cccccc00
  | 2, 0 => 0xaaafaaafaaafaaaf0f0f0f0f0c0c0c0cffffffffffffaaaafffffffffff0fff0f0f0f0fff0f0f0ffaaaaaaaaaaaaffffffffffff0000f0f0fefefefefefefefe
  | 2, 1 => 0x33333333222222220f0f0f0f0f0f00000000ffff0000cccc0000000003030303fffaffaafffaffaaff00ff00ff33ff33cccccccccfcfcfcff0f0c0c0f0f0c0c0
  | 2, 2 => 0xaaaaaaaaa8a8a8a8ffff000fffff000f0000000011111111f0f0f0f0f0f0fffffffcffccfffcffcc3333330033333300ffff3030ffff3030ffffffffffc0ffc0
  | 2, 3 => 0xff00fff0ff00fff00f0c0f0c0f0c0f0cffeeffaaffeeffaaffccff00ffccff00ffffffff0f0f0f0fffffccccf0f0c0c0fffffffffff0ff00aaaaaaffaaaaaaff
  | 2, 4 => 0xcccccccccc00cc003322332233223322aaaaaaaaaaffaaff00001111000011110000005500000055ccc0ccc0ccc0ccc0fff0fff0ffc0ffc0ffffffff0000cccc
  | 2, 5 => 0x3f3f3f3fffffffffe0e0e0e0cccccccccccc0000ff0fff00ff0fff00aaaaaaaabbbbbbbb3333222233332222fffffffff0f0c0c00000000f0000000f
  | 2, 6 => 0xffffffffffffffccfffffffff0f0a0a03030303030303030fffffffffffffafaf0c0f0c0f0c0f0c0ff00ff00ff0fff0f000f00ff000f00ffffffffc0ffffffc0
  | 2, 7 => 0xfcfc0000fcfc00000000ffcc0000ffccf0f0f0f0f0fff0fffffffffcfffffffcf3f3f0f0f3f3f0f00000000000000f0ffffffffffafaaaaabbbbaaaabbbbaaaa
  | 2, 8 => 0xffffffff000000fffffefffefffefffefff0ccc0fff0ccc0fffffffafffffffa00000000005500550f0a0f0a0f0a0f0affffccccff00cc00f0f0f0f0f3f3f3f3
  | 2, 9 => 0xffffffffffffc0c0fff0fff0fff0ff00ffffff00f0f0f000ffffffff0f0f0000f0f0f3f3f0f0f3f3ff00ff00ff00ffffffffffff00003333ccccccffccccccff
  | 2, 10 => 0xfafa0000fafa00000000030300000303000005050000050500050005000500050000ffff0000aaaaffffffff000f000fff33ff00ff33ff000000ffaa0000ffaa
  | 2, 11 => 0xffffff00cccccc00fff0ffc0fff0ffc0cccfcccfcccfcccfffffffeeffffffeeaaaaaaaaafafafafffffffffffccff00fffffffffffffcfcfffffffffefefefe
  | 2, 12 => 0xffffffffffffeeeeffff0000ffff00ff0011001100110011fffffffff0c0f0c00000eeee0000eeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3020140102a818120e00815408080500400a09020380200503010281206a81812130204940c040500422a060200c04105030241e0403a818080e0083540c090601010a0602020160a503024100702a82408080380140c03010040aa040180802005
  | 5, 0, 1 => 0xc1e0481010a060486c340550301006010ea818121c0204940c040402820a06048502405503010361a06a86430170100540c04040282ca060202014155
  | 6, 0, 0 => 0x1808080500540c09020205c0160001812040700545a04040b002006030240808008ad80c04040a8240d6030245208010158500604810102760301010021303580c09128900401603024080811805844060c010021d60302408021084580c0910008020560f818120f0204980c090106822056
  | 6, 0, 1 => 0x4810103d0080180c09020205434616810103c080018083b01004740061c86470080087580c2d040b002056030240802008dd80c091b0106a1a603010100a008d180c09020cc3a116030240808010c9810010e8141a00604820041602801812310202002006030240808008c180c2f04810101d6
  | 6, 0, 2 => 0x302408080111580c0907810520260302410021f81580c091f0d42005603024103d0081580c0409004220d6030b4103c0801580c090200802446030ec0401028e980c0902020044360302410020090981208010680a0060301010410083583e0604810104060481010021f801812041f0d420006
  | 6, 0, 3 => 0x1693c0808008018440602008023a61c86470020084580c09040088c056030609c040087581204268200400604810984b010018723804008024a6010042205068018441f0c010040160302408080912580c0404120240d60c8242e08010058303b010040a0060c91c120f0100581204040088c006
  | 6, 0, 4 => 0x302408012b84588e0604810101a60302024010283580c04040082a0d603010201d0883580c090114022056030101056008358120404008aa006030241e04010fd80808090041a0060315012041a86980c0404004a60d62914408080100181204011402200623818120404059812010e8440a006
  | 6, 0, 5 => 0x3148ba040407580c092e02004016030b408081e05580c04041543a0d603010105b0083580c0902020045a60481004330880181204040a8240060001812040a04940c09020a8045960302408080a87580c0902020b001604810100213001844060c0080205604810102a0100180c0904008aa056
  | 6, 0, 6 => 0x3024ca0426009812040900422006030241e040115580c0902020046460302408080098d80c0f02048020d60481010410080180808080741a006030107801088d1832060483cc40261118430040100580c6002020023460302404330881580c5f04810021d603010105e0083580c09040084c056
  | 6, 0, 7 => 0x3024dc020096581204041202400603060da040087580c041d808203a6030240808011b18c20604810361a6031ac12040407580c0404008860d60302424010881580c09020082a1163501812040404981204041a404006031a010020099d80c09288101012603020201d02835812040419804006
  | 6, 0, 8 => 0x306076020801580c081e0040a346049c008080100180c2d04820540560481010012980180802080441a006030240808378058000604810361a5030b408081e10d830041d8082000603010104000835808081e004680061682408081500180c1827008020560302408082187580c0400874220d6
  | 6, 0, 9 => 0x302410020a81580c0404008e60d603024201d08815812041e804220060302448020081580808011541a0060301010013903580c04040f02c3460482024010280180c0902020047160481010020a80180c3834020021d60300820110283581204080742200603010103c0a8d180c180b81004016
  | 6, 0, 10 => 0x301010150e835844060c010041063081808080b0358083e1a8041a00603148ba08010158ee0401004ec006030247a010881580808150081a006030200455028358500604810101260302408022184580c09021d40401604810105b00801872190c03c04016030240808011d180c2d0481010076
  | 6, 0, 11 => 0x340101002009f98c20602020340d604810fa013e0018120f02048020060400820050680180c0902008027b6030f86a010283580c7701004ec0560302054020283580c04040583a0d603024105b0081580c0902020047a6030b4120f020a980c09020200479604810105e0080180c090202004786
  | 6, 0, 12 => 0x302408084080580c0902020661d6030106a014003583e0602020240d6031ac12080101580c0909810980260303c08022a835800060200c0401504810100221801832060483c2401603024fa013e01580c04040683a0d60c1b408020080181208080740a006030240808009fd872191c02004106
  | 6, 0, 13 => 0x3081812040b04580c2d300200205603024ba040404980c0401058220d60481054020880181204041000200603010100200a1985a041e004220060302408080121580c0f020a8040d60321008080903580c0904008860560c88830040100580c090202004836030107c350d03580c090202104016
  | 6, 0, 14 => 0x481010350d0018120404004e40063081812040d04580c0401068220d604810988a0100181202080440a0060302410350b01580c1802008028960c8e01002009f980c09150082205603010102c008d180c2d1e004220560302408080b2218000604810100750481010350b00180c04040090e0d6
  | 6, 0, 15 => 0x3148102c0101580c0902020028e60f81812040904580808010581a0060302410350d01580c0902020048d60302410013901583e06048101041603024988a010158120404008e6006032300808458058a404040b0040060309410020083580c04040f0203460302408080d22180c2d04810103f6
  | 6, 1, 0 => 0x16810103c0b00180c09020f420116030241e041a85980c0933008220563081812080b0158123e1a8040a0060323008080087580c0902240040160302004160283581208150080a0060481010160e80180c0942010241160302408080123d85a081e0040a00603024100239815812043300822006
  | 6, 1, 1 => 0x30241e041a869872192f810040163081812080d01580c041d8043a3a603020041a0283581204040683a0060481010021980180c2d040f02c0560313c0808008d180c04040087e0d60302408083c87580c041f0d4200d61c86524080100580c09040583a0564881812040404980808010681a006
  | 6, 1, 2 => 0x30246a014001583e0604820240560c01076010e8018120f020a80400604a1008080900180c0902020049560302408080925181204041204e006048107c350d00180c93020200401603024101a0e81580c090400866056030244a0200845812041a80500006030b408080500583e060481010536
  | 6, 1, 3 => 0x1c9a008080087580c0926050040560302408980100580c010e8440a0d60302408120096580c0901058220560325c120800815832060483c540260306076010e81580c040422c020d6030247c350d015808010e8441a006030247c1b00815812040105822006030612c020081581208330080a006
  | 6, 1, 4 => 0xc0902020029a603148a204040758120401068220060f81812040417980c0404264020d603024080801055872190400802676
  | 7, 0, 0 => 0x1812085100802057002840c0902020021d700018080801005280d70006008081d8080200700018a40902120041170001812040400802a07000000c0902020b60160027c0c0902020cc027000185a09020206a167000180808008741a347002740c0404008200d7002780c094201010027002740c04010041a9c7000181204040082c347000e432090782004017000181002008141a9b7
  | 7, 0, 1 => 0x640c3804820041070007c0c090202004a87000640c2d0202078017001840c095281010107002740c090229c04017000000c041f0d4020d6002100808010041a007000000c7702008027660001812040429804017000194a0404008200d70001870090202004a47000000c04040a8040d600019240902020021d7000240802008441a0070001946090200802117000880c090202004107
  | 7, 0, 2 => 0x1840c6b04810100270002410021e0040a0070007c0c090202004ac7000247c08010040a007000640c2f0481010027000b40808010041a0070007c0c090202004127000640c090202054027000000808010401a00600024080255804220070001812042602004947002740c0955010040170007c0c08010040a0d7002740c0902020201d7000101002008441a0070006552090202004017
  | 7, 0, 3 => 0x1812a502020201d7000180808010041ab2700019620404008020d7002c00c0904008020570007c0c092602004057002c00c0902090040170001830081d80802057000181e04040043a0d7002bc0c0404008020d7000181204040043a947000181204040043aae700018120f02020041670002508042602004007001840c18020ec04017000195a090202004017000640c09020f86a017
  | 7, 0, 4 => 0x185a095b810100170007c0c09040043a057002d80c0902020041070002408080087422007002c00c60020200401700018120404008203a7000e40cb50202004017001840c0401004220d7002840c09020f86a017002780c0902020240170007c0cb404810100270001812840202004a8700018300902020021d7000250804040043a0070001812b30202004017000181202008440a0d7
  | 7, 0, 5 => 0x1812360200802117000e4120404008024a7000e40c09020f86a0170001812040412002347000000c090781024016000181204008757011700018125d0400802057000185a08010040a0d7000e40c090202054027000000c08010400a0d60001812025580422057000b41204040043a007000001204040403a006000180808010041a887000181002008440a0d70001010021a8041a007
  | 7, 0, 6 => 0x24da040400802007001840c2d3001010017001840c09020043a117000181204040043aba700018083e04008200d7000000c09021f4027c6000185a09078106a01700019620902020021d7000196809420101002700018080200874220d7002c00c0902020041670001812080a00802057001840c2d048200205700018120f0202004b970014812040100422007002bc0c0902020021d7
  | 7, 0, 7 => 0x2440c090200802117000000c09040403a056000e4320902008021170001810021a8040a0d700018120401004227e7001840c540481010017002f80c09020200401700024084c04048020070001812040400802bd700018120800874220570001812042600802597000e40c180200802117000181204040043abc7000185a090202002bb700018a80404008020d7001840c09020f810107
  | 7, 0, 8 => 0x18a409010042205700018080861808020d70001812c20202080017000000c0401004220d6001840c2d0481010167002740c1802008020d700018120404048020d700019622d0202078017000181204040043ac17003000c0404008020d70006012040400820007000185a09040043a05700018120f02020041a7000185a090202004bf7000185a04040082c0d7000180808240041a9b7
  | 7, 0, 9 => 0x185a09020202c1d700018124c0404802057003200c09020200401700024083e04008340070002408081500802007000181204040043ac770014812040412004007003180c0902020040170001812040400802c57000000c09020200443600018a80902020021d7000e40c0904008200570002408080109c02007000181204008742276700024080801005000070001812c40202004017
  | 7, 0, 10 => 0x181204040043a67700018a82d02020780170001812a50232c1001700019240902008021170006444090202004017002840c090200802117000000c09020043a116002740c1804810021d700018300904008200570001812ca5282004017000000c090218810026003240c090202004017000880c18020200401700019680902020240170011c0c090202004107003000c0902020021d7
  | 7, 0, 11 => 0x18300f368100401700018a809020f86a0170001812081500802057000e40c0404008023a700018a4090412004057000000c090233c04016000199c090202004017003340c0902020040170007c0c09078109802700018300f020ec04017002740c090200820117003300c090202004017000640c0902020cc027002740c090202116017000181208010050005700018084c040043a0d7
  | 7, 0, 12 => 0x196e0404008020d7000240808008757000700024080801005a20070002408080100538007000185a0404120020d700025080401004220070001812aa0400802597003400c09020080211700018300902020820170001812a50200820117000000c09020a804116000181e0401004220d70001812040100422947000000c2d020f002116000241002008141a00700018123e0400834057
  | 7, 0, 13 => 0x1840c08010040a0d700018120f020043a117002bc0c09020080211700018a4096a01010027000185a090213010487002740c0902021320170001812040400820597000b412040100422007000101002008741a0070000012040104022006000181208010040ad37000e432380482004017000246c040400802007000000c09020206a166003480c0902020040170007c0c090100422057
  | 7, 0, 14 => 0x2408021a8042200700018120801005a20570001812040400802da700018080801005760d7000181208010040a9c7003640c09020200401700019b00404008020d7000640cd70481010017000180808010041ad670001962090200802117000181e04010d4020d7000181204040080289700018700902020ac017002740c090202004d570011c0c09020f8100170001812ca0202004107
  | 7, 0, 15 => 0x1808dd04008020d700018120f02020800170001870090202004167001840c09040043a0570001812dc0202004017000000c0902131140260001812040400802db7000185a09010042205700024087d0100422007000181002008740a0d7000000c090104022056001481208010040a007001840c090202002bb700018120401004228870001812080087570057001840cd80481010017
  | 7, 1, 0 => 0x1812e0020200401700024080200844f800700018300907810041070002408083300802007002755209020200401700019b00902020021d7000181208010040a7e7002740c2d0202078017000000c09020200272600019be0902020040170001812040100422de7001a80c090202004017000181204040403a0d7000e40c18040080205700018120f0213024017000187004040043a0d7
  | 7, 1, 1 => 0x18120f020a80401700018127d0100422057000000c090202004736000648e0902020040170007c0c090238c10027003000c090200802117000185a09020082c117002740c09020f86a0170024812040400802007003880c0902020021d70001812021a804220570001924090238404017002740c090202054027000180808008741a9c7000000c09020206a1a600018a8090200802117
  | 7, 1, 2 => 0x3c0808010041a00700024080801005280070001812040100422e7700018120200844f805700018120833008020570001812040400820347000005a04040f00200600018084c01004220d7000640c0902020ac0170001812040100422677000180808010041ae67000a00c52048101002700019ca0404008020d700018083e04008020d700019b02d0202078017003900c090202004017
  | 7, 1, 3 => 0x18700902020041a7000000c09021980411600000c20604810101660000012041f0d4020060001812360202004b97002840c090400802057000254a0404008200070001812840238c10027000180808013a4020d7000185a09020206a107000000c04040082c0d6000001204040a8040060007c0ce8048101002700018700902020bc0170001812a502020023470007c0c090208004017
  | 7, 1, 4 => 0x180808010041a497000e40c090209004017000640c04040043a0d7000180808010401a9b7003b80c0902020040170001812040400802ed7000240808160080200700018300902008025970001812ec0202004017000640c090202004167002740c090400820057000640c9204820040170001812040400802eb70001812040400802ea700018120f0200802d37000e48e090202004017
  | 7, 1, 5 => 0x18084c04120040d7000000c09040a8040560001812040400802f47002c412040400802007000000c09020202c1d6000240808013cc020070002408082580802007000241e04040043a007000181204043c80401700018123602020041a7000000c2d040f002056000194a04040041a9b70001812040400802f170001812040400802f07000e40c0902020ac0170001812ef0200802117
  | 7, 1, 6 => 0x185a090212002117000180808240043a0d700019b0090202004a47000241002008440a007002740c0902008023a7000640c0f04008020d7000000c091f0d402056000180808013e0020d7000181204040043af770001812042602004497002d80c090202004f670001812f502020540270001812a50202004a47000640c5f048100401700018120f02008029c70007c0c096101010027
  | 7, 1, 7 => 0xe40c18078100401700024080200874220070001812040400802fa7000000c0404008340d6002780c0404008020d70001812b70200802117000e40c04040043a0d7000000c2d0202078166000185a090202004f970001812081600802057000b41208010040a007000181204040043a497000185a091282004017000e40c090202004167000001208010400a006002bc0c4e0202004017
  | 7, 1, 8 => 0x2c00c090202004107000640c0907820021d7000183004040043a0d70015012040400802007001840c09010042205700019f8090202004017000180808013ec020d7000183009020200416700024080200844ec007002780c090202132017001840c09020f83601700000c20604810101a60001962090400802057000240808010f02000700024083e0400820007002bc0c090400802057
  | 7, 1, 9 => 0x1812040400802ff70001812040100422fe7000000c0902020341d600018080801040220d7000180808013f4020d7002780c0902020021d70001812040100422bb7002740c0902020cc02700019b0090200802117000b41204040082c007000181208010040a887002c00c0952810100170002410021a8040a00700018120401040220d700018700401004220d7000640c0902020041a7
  | 7, 1, 10 => 0x187009020043a11700018a8090400802057001840c2d04810101070007c0c5202020040d70001812040400a04017004040c090202004017000185aa502020020d700018120200844ec05700018090004008020d7000109808010041a007000181208010f02005700024080801004ce00700018123e0400820057000185a0404008200d70001812020087422057002840c0902020041a7
  | 7, 1, 11 => 0x180808010041a4a7000000c09020f836016001dc1204040080200700018080801048020d7000000c1802258040160000012040419804006000000c09020d402806004100c09021b8040170001812c20202024017000185a09040082c057000003e060481010126000180808010041abd7000181204818200401700018080801005500d7000e40c0902020041a7002740c182701004017
  | 7, 1, 12 => 0x7c0c5204810101d7000189808010040a0d700018120401004230670002408081d8043a007004140c094201010027000640c18020ec0401700018a48402020040d700024084c040043a007000000c09020f86a1a600018300902020041a7000185a0902020201d70001870090233c04017000180808010d4200d7002740c180480802057002740c090781004107000180808012b0020d7
  | 7, 1, 13 => 0x241e04010042200700018120404424040170002408088400802007000192418020ec040170001812040400a0e017000640c0401004220d70001870095b82004017000000c18020ec021d6000e40c380202004107000640c090400802677000000c090781054026000000c0942010101260001812084b0080205700018126802020021d700019680404008020d700018a8090202004167
  | 7, 1, 14 => 0x18120404008030c700018130b02020040170001812081d8043a057004100c09020200410700018124c040043a0570001812040100422f77000000c0902130280260001812c402020021d700018a40942010101d7000b412040412002007000000c0400874220d600018130a020200401700018ee090400802057000000c09020082c116000000c090419804056000181204040043a4a7
  | 7, 1, 15 => 0x181313020200401700018120404008031270001812040100422497000640c09020043a11700018120f04008024a70001a220902020021d7004400c090202004017000640c09021881002700018084801004220d7000181204040043b0f7002bc0c09078100401700018120404008030e700019680902020021d700018120404008030d7001840c090208004017000256e040400802007
  | 7, 2, 0 => 0x640c090233c04017001840c09020a410027000240808010401a0070001812040400803157000e00808010041a007000249e0404008020070001812048a02004017000241e04010d4020070001812040100422a070001812088400802057001840c090202004f97000a00c090208004017002740c090200802597001840c0912820040170001812040400802347000e40c0401004220d7
  | 7, 2, 1 => 0x241002008740a007002bc0c18020ec040170001a340902020040170007c0c8402020040d7004640c0902020040170001812ca42020040170001812040400a300170001010020083538007000640c090780802117000240808010057600700018a80902020041a7001840c0902020051770001812080d80802057000185a09041200205700360120404008020070001a2c090202004017
  | 7, 2, 2 => 0xe40c090233c04017000183009020043a117001840c0404008200d700018120f8e020040170002408a70400802007000181208010400a0d7000000c090208004016000e01204040043a0070011c0c2d0481010017000000c0902008341160001812040400820d37000640c095b82004017002780c0902008021170001812040412004f77000e40c09020043a1170046c0c090400802057
  | 7, 2, 3 => 0x18131d020200401700018a409020f86a017000185a096a01010017003480c0902020021d7002740c04040043a0d70007c0c0942010101d7000180808010041ada7000640c3804008020d7000181002008141a9c7000255404040080200700018a4090202054027000640c383402004017000640c09078086a017001840ca502020020d7002740c09020200416700019246d0202004017
  | 7, 2, 4 => 0x185a0902008201170001812a50202004167000180808010403a0d700018a818020ec040170001812040400803237000181236020200410700018080801488020d7000000c09020a410026000181204040403ab870001812650202004017000181e0426008020d700018120f02020240170001813210202004017004800c0404008020d700018131f020200401700018120401004231e7
  | 7, 2, 5 => 0x2d80c0404008020d7000e40c180202004107002a40c090200802117000640c3804820021d7002d80c68020200401700018ee0907810040170001812a704008020570007c0c52048100411700019b0090202004167001840c0902020201d7000185a09528100211700024083b0100422007000194a04040043a0d700024084c01004220070007c0c090202132017000880c0902020021d7
  | 7, 2, 6 => 0x181204040080328700018125102020021d70001808080149c020d70007c0c09021301012700018120401004224a700024080801005ee007004100c18048100401700018120f02130021d7000e432090202004107000000808008741a00600018120404008207e700018700404008027e7000181204040043b267000001204040082c0060001812040400a4a0170001812040400803247
  | 7, 2, 7 => 0x7c0c0902020042770007c0c2d0202078017002d80c0902020021d7001840c041f020020d7000181204040043a3a7000196809020080211700018120f02420040170001968090202082017002740c0902020041a700018123b010042205700018a4090202004d1700018124c01004220570001812a50202004b97000000c09079b80401600018a4094201004117000101048010041a007
  | 7, 2, 8 => 0x240808240043a0070007c0c09020f86a017002840c0902020041070001812a502020041a7000181208010040af77000600808010041a007000181204040043b2a70007c0c090202054027000240808013e002007004a40c090202004017000a00c2d0481010017000000c08008740a0d6000181284021301012700018120f0206c0401700024084c0412004007000000c09040082c056
  | 7, 2, 9 => 0x18132c020080211700018131c02008021170000012040400834006000e40c08010040a0d7000185a84020207801700019be090202054027001a80c0902020540270001830090200802d3700018a4090202082017000181208010040a4970001812040400a5601700018083e040043a0d7002440c520481010027000181048010040a0d70046c0c0907810040170001924090202004107
  | 7, 2, 10 => 0x11c0c0404008020d700019680902020900270027c0c090202004017000181284020f86a017000601204040043a00700018120404008032f7004b80c09020200401700018080801004f80d7000000c2d0202078106002c00c090202004f9700018124c0412004057000000c041d808023a600019180f02020040170001812840202054027002c00c091282004017000180808014b4020d7
  | 7, 2, 11 => 0x2740c0401004220d70007c0c094201004117002780c090400802057000e40c09040043a0570002408080104022007000000c0902020043f6001840c090232c100170001812040400803317000000c09020f86a106000181208240043a0570001a60090202004017002740c18020ec04017000183008010040a0d7000e012040100422007000181e0404008200d7000181e04010041a9c7
  | 7, 2, 12 => 0x1812d402130100270002408080100550007000880c090200802117000183009040043a05700018120f02020201d7002bc0c0902020041070001830090202004bf700019d00404008020d7000b412a5020200200700018120f0229c0401700018700904008024a70001830a5020ec040170002409000400802007000b412040400820007000000c09040083405600019a80404008020d7
  | 7, 2, 13 => 0x1812080104022057000240808010d420007000e432180202004017000640c380480802117000240808012b00200700018a409020200494700018300404008027e7004d00c090202004017000181204040d402347001840c0952810021170002408080104802007001840c0902008201170002408089980802007000194a0401004220d70000030041d808020060001813320202004017
  | 7, 2, 14 => 0x18080801004b20d70001813000400802057000249808010040a00700019d00902020021d7000185a09040082005700148128402020040070001812a50202002887000000802008441a0060c8181204042280401800064120404008027e7000240808012ac020070001812040400820887000240808010066a0070001812d402020021d7000181204010cc02117002740c09020043a117
  | 7, 2, 15 => 0xe40c920202004017000000c181d80802056000883e09020200401700018120401040227670001812080100550057004dc0c0902020040170001812a5020043a117002a40c090400802057004d80c090202004017000000c090202004466004040c0404008020d700019840404008020d70007c0c520482004057002d01204040080200700024103b010040a007000185a090202004a47
  | 7, 3, 0 => 0x1870090202024017000000c090213096026000181204040043a597003000c090202004107000000c02008440a0d6000a00c0404008020d700018124e02020021d7000181204044e0021d7002d412040400802007000181208012ac020570007c0c0902020cc0270000012040087422006000181208010066a057000181208010d420057002d80c09020080211700018a8090202004107
  | 7, 3, 1 => 0x4e40c090202004017000a00c090213010027000181204040082067700018120f021309002700018083e01004220d700018a8090202004bf70001812041e808021170002638040400802007000185a090200802117000196809040080205700024084801004220070001812ca02020021d70001812c202020021d7002740c180481004107000000c090213410026000185a095281010167
  | 7, 3, 2 => 0x7c0c090202004947004100c8c0202004017000196a090400802057000000c090087422056000180808008766a0d7000a00c0902020021d70001812041f0200288700024083e040d4020070001812049e820040170001a7809020200401700018128402020cc0270001812049d820021d700018300f02008020d700018120404008033a700018126002020021d7001840c09020f802117
  | 7, 3, 3 => 0x180808010041a347000000c0404048020d600018300907810021d7000e40c090100422057000181204040043a767000e40c180225804017004140c0404008020d700018124801004220570002408080100536007000180808010041b0d7000180808010041b3e70001812040100422ea7000000c0902008a0116002840c0902021f6017002780c0907810040170006012040100422007
  | 7, 3, 4 => 0x2740c08010040a0d7004140c0902020021d700018a404040043a0d70000044060c01004016000640c090202024017000183009010042205700018120f0200820117000000c09020200455600018120f02021160170011c0c0902008021170001870090202004f67002940808010041a00700018123e040d402057001840c090202002347002c00c09020225a017000640c098e02004017
  | 7, 3, 5 => 0x880c090400802057000254a04040043a007000181204a00200401700018120f0200802a87000240808010403a00700024a2040400802007001840c04040041a9b70001812d40200802117000181204040043a347000e40c04010042276700024080801488020070001812b70202004107000181204040043b127002740c0902008029c700024093f0400802007000241e042600802007
  | 7, 3, 6 => 0x1812040400820bb70001812130202004017000001002008141a00600019b0090202004107000185a04040f002347000000c090202004266002740c09040043a057000e40c09020202401700018120f020095601700018700404008200d700018120f020086a1070001a820902020040170002408080100474007001840c0904008200570001812040400802ae700019d0090200802117
  | 7, 3, 7 => 0x1812040400803437000107c08010041a0070001812040100423427000185a090202054017000640c0907930040170001830090202024017000181208010403a057000185a52048101048700018a40902020bc017000000c090200866116000196809078100401700018120f0202004d57000e40c040400802677000180808010401a9c700018133f04008020570001a3e0404008020d7
  | 7, 3, 8 => 0x1208008740a006000196a090781004017002d80c0902020ac017002c00c0404008020d70007c0c0426020040d70001812040400802ba70000072191c020040160001813460202004017000181208010040a3a700018700902020201d70001812ca02008021170046c12040400802d37000640c090202004f670001812c2020080211700018134502020040170001a88090202004017
  | 7, 3, 9 => 0x1812040400802c17002740c920481004017002840c0902020051770002408083e8080200700088c209020200401700024083e040043a007000185a0f0202078017000241048010040a007000185a090209004017000a00c090200802117000196818020ec04017002bc0c090225804017001dc1204010042200700018123602022440170007c0c04040043a0d7002840c090206c04017
  | 7, 3, 10 => 0x1812040400802de7000e40c090202004f67000185a090202004157002c00c0902020021d70007c0c0902130101d7001840c091f02002057000640c8c0202004017001840c2d02020020d7000e40c090202004f9700018120f0202054027000181204045200401700019080426020040d70051c0c090202004017000e40c091282004017000181204010d402597000187c08010040a0d7
  | 7, 3, 11 => 0x18ee090100422057002740c0f02008020d70002408cb0400802007000185a090202002d1700018080800874220d70002408e30400802007000601208010040a007000241e0404008200070001812040400802c77000640c09079b804017000190804040043a0d700018a809020200401700024080801004f8007000640c0404008200d700018120400874220d700018120f020f86a017
  | 7, 3, 12 => 0x181204a582004017004140c09020080211700018120401004230e700018a40401004220d700025a804040080200700018134a0202004017005240c090202004017004100c09020211601700018128402130101d7002c00c2d0202078017000181204040082a0170001812083e8080205700018123e040043a05700018125d02020021d7000185a04040043a0d7000000c04040403a0d6
  | 7, 3, 13 => 0x18134e020200401700018084c04048020d7000254a0401004220070001812cb04008020570001812e304008020570002408084500802007002740c0907810021d700018080801154020d70011c0c0904008020570001812040100422347000000c0902048021160001a9a090202004017000e40c0404008200d7003a012040400802007000640c0902020201d7005300c090200802117
  | 7, 3, 14 => 0xe40c0902020201d700024080801004b200700018080801005000d7000180802008441a9b7000e40c3802020021d700018135102020021d700019b00902021f0017002740c09010042205700018a409020043a117000180808010041b507004100c0404008020d7000640c0907820041070053c0c09020200401700018300404008200d700018128402020bc0170002408087080802007
  | 7, 3, 15 => 0x181208450080205700018083e04008340d700018080815008020d7000180808010041b53700018a40404120040d7000185a0902020041a70002594040400802007005480c090202004017001840c090202002807004100c090202004d57000258404040080200700018120f02008023a700018a80902420040170046c0c09010042205700018126d02020021d70002408080100570007
  | 7, 4, 0 => 0x7c0c0401004220d7005600c09020200401700018120801005700570002409570400802007000181204040080356700018124e0400802057000001202008440a006000255404010042200700018700902008201170007c0c18020ec04017004100c0902020021d7000181204040080355700018300902020201d7001840c09020f8101a7000181204040080354700018a4090202004497
  | 7, 4, 1 => 0x2740c090202024017000183084020ec04017000185a095281010107001840c090209004017000640c0904008025970002408081d80820007000000c2d04810102a600018120f02020cc027000240808008741a00700024080801004ec0070002408021e0042200700024083e0100422007005680c09020200401700018a40902020901d7000180808010041ad37005640c090202004017
  | 7, 4, 2 => 0x18080801005a20d70007c0c09020043a117000a00c09040080205700019080401004220d7000000c18020ec0410600018131d02020cc027000240808008766a007000000c04040f002346002a40c090202004107002c00c0902008021170007c0c0902130041170001812040400802d670001812600400802057000640c0965020040170001812040400ab601700060120f0200802007
  | 7, 4, 3 => 0x181208008740a0d700018120801004ec057001840c091b010100170001812021e00422057001840c09020200416700018123e0100422057000185a0401004220d70007c0c090202004f77000000c0401040220d60001ab8090202004017001480808010041a007000186c0404008020d7002740c770481004017000181204040043ad37000181357040080205700018120404008204a7
  | 7, 4, 4 => 0x185a090202002887000b41204040d402007000640c090200820117000185a090202004437000640c090202116017000181217020200401700018135e0202004017000240808010046800700019d00902020bc01700000120404048020060001812040457404017001840c2d04810021170011c0c090781004017001840c04040043a0d70001812081d808200570001812840213004117
  | 7, 4, 5 => 0x2d80c090233c04017000196a090202004107000000c09020403a1160001870b50202004017001481204040043a00700018123602020021d7000180808010041b6070001abe0902020040170001812840202004f77000000c090209004016000640c180483c04017002440c0404008020d7000e4320404008020d7000181208008766a057000e432680202004017000181284020043a117
  | 7, 4, 6 => 0x18120f0222804017000181208010040a347002740c090202005177000000c09040480205600018700902020540270001812040400803627002440c0902130100270001812840202004497000000c09020200415600010100200835360070001812040400803067004140c090400802057005840c09020200401700018a408010040a0d7000185a09020043a1170001812f50202004017
  | 7, 4, 7 => 0x3000c2d0481010017000181204040082a34700018080200844f80d7003000c09020224e017002440c0902020021d70001812840202080017000e40c090200820117000e4320902020021d7000185a09040d402057005900c090202004017000181204040043a7e7000e40c380200802117000187009020f86a0170001ac609020200401700018131c0202004107000e40c1802020021d7
  | 7, 4, 8 => 0x4100c090200802117002740c8c02020040170001830090200820117000181236020f86a01700019240404008020d7000000c09020f402116000640c090202004d5700018a409040043a057001840c0902020041a7002840c0404008020d7000000c04040043a0d6001840c0902004227c7000000c0404008aa0d6000e0120404008200070002408085100802007
  | 8, 0, 0 => 0xc81830090202004018002780c09020200401730818120404008020d8000e40c0902020021d70f8181204040080211800018120404120021d7030241e040400878018030241e041f02004018000640c09078200401700018300404008020d700018120426020900270c81812040412004018000e40c0404008020d70001812040400802497000640c0902020021d700018080824008020d7
  | 8, 0, 1 => 0x30254a04040ec04018030b4128402020040180f8181204040086a0180306012040412004018030254a042602004018030e012040400802678030240808010043a0d803025080404008021180001870090200802117032483009020200401800018300902020021d7033a0a40902020040181c818120404120040184e8181204040ec040184e818120426020040180f8185a090202004018
  | 8, 0, 2 => 0x30818a4090202004018000000c18020ec04016032c412040412004018030250804040086a0180001812040400802a87002a40c0902020040170007c0c520481010027000185a0952810100170002408081d80802007000181204800200401700024084c0400802007000185a0902020041071c81830090202004018030b4120404008021180001812040400820117822740c090202004018
  | 8, 0, 3 => 0x640c09020080211703148120404008021d8600640c0902020040184e81812040400802d3800019680902020040170001812081d80802057578183009020200401800018124c040080205700018a4094201010027000000c0401004220d600018120404009560170001812040400803357000181204040086a10700018120404008024a7578e40c090202004018000181204044cc04017
  | 8, 0, 4 => 0x1c81812040425804018030246ca502020040180001812041f0206a017000e0120404008020070336070090202004018000e40c090200802117031503009020200401882818a409020200401800018131c02020040170001812042400802117033a012840202004018030241e0404008020d803025a8840202004018000196a090202004017000000c09020043a1164e81870090202004018
  | 8, 0, 5 => 0x640c380482004017001840c09528101001703148120f0202004018308185a090202004018001840c090202004107000194a0404008020d7000880c09020200401730818120404008021184f0181204260200401830818128402020040180f818120404008021d80302584840202004018002740c0404008020d70007c0c0942010100271407c0c0902020040180001830090200802117
  | 8, 0, 6 => 0x3024084c04008020d8000001204040043a006030254a040412004018002d80c09020200401700018120404008023a70001812a502020021d7030246c041f0200401800018120404008201d78287c0c0902020040184e8181204041200401800018120f0213004017000000808010041a00603025080404008021d850a740c090202004018030e012041f02004018002740c0902020021d7
  | 8, 0, 7 => 0xc818120404008780180f818120f02020040180c81812041f02004018032d012042602004018030b41204040080234857a740c0902020040180306012a50202004018001840c09020f810017030e0120404009f001800018083e04008020d7000185a09020200401700024080824008020071c81812a502020040180001812040400802117000000c08010040a0d64e81830090202004018
  | 8, 0, 8 => 0x18120465820040170001812047182004017000183009040080205700018120f02020041070011c0c0902020040171c81812041f02004018030241e040400802118000e40c0904008020575081812041f02004018000181204041f4040170001812041f020021d7000181208240080205700018ee0902008021170006012040400802007030241e040400a44018000000c09040043a056
  | 8, 0, 9 => 0x181204040080259700000120401004220060001812040438404017580185a0902020040180001812a502008021170001812040422804017141840c0902020040186001812a50202004018030241e04040086a01800019d00902020040170046c0c09020080211730818126002020040180001812d40202004017002740c0902008021170306012041f02004018030b4120f0202004018
  | 8, 0, 10 => 0x181204040ec04107000181204040043a0d7000181204010f0021170c818120404008024a80001812041f00802117030250804040ec040180c818120404008020d8000000c0901004220560c81812680202004018000a00c0902020040170001812aa02008021170315012041f02004018030e0a40902020040180f8181204040ec040180001812ca02020040170001812c20202004017
  | 8, 0, 11 => 0x254a040400802007000185a09020206a0170c818a409020200401800018120404008023470336012a50202004018000000c09020202401630818120f0202004018004140c09020200401700018a40404008020d703025840f0202004018030241e040400802598000181204040043b35703024080824008020d84e81812a502020040180001830090781004017030b412042602004018
  | 8, 0, 12 => 0x4887c0c090202004018030e05a09020200401800018700902020041070001812040428804017030e0120404008021181c818a40902020040184e818120404008780184e81812041f020040185b01870090202004018581840c090202004018032d030090202004018000180808010041a9b7002740c09040080205700018a40902020021d7030241e0404008021d80f81870090202004018
  | 8, 0, 13 => 0x308181204260200401800019080404008020d700018120401004220d70302584042602004018032c4a4090202004018002c00c0902020040170007c0c090213010027000183004040ec040174881812840202004018030e01204040086a018000240808010f00200700024083e04008020070007c0c0404008020d703060a4090202004018000001208010040a006030254a041f02004018
  | 8, 0, 14 => 0x640c0902020041070c81812040400a4e0180c818120404008021180001812040405004017001840c2d04810100174f2740c0902020040180001812840213010027000181208010f00205700018123e0400802057000185a0404008020d75b0640c090202004018000000c0404008200d6000181204012ac0211700018080801004220d7308181204040ec040180007c0c0902020021d7
  | 8, 0, 15 => 0x30b4120404120040181c818120404008021180c8181204040086a01800018a40902008021171c81812840202004018033a0700902020040185b0e40c090202004018000185a0902020021d70f81830090202004018000000c0902020201d6000180808010d4020d7002740c090781004017000181204040043a1174e818120404009f60180c8185a09020200401800018128402020021d7
  | 8, 1, 0 => 0x181204040a80401700018a40902020900270001812040400802807030254a0404008020d830818700902020040181c8181204040086a018030605a090202004018004100c090202004017000183009020200410700018120426020240174e818120404008020d803060128402020040181c8185a090202004018000e40c090202004107030e012040438404018000e40c380202004017
  | 8, 1, 1 => 0x1840c0404008020d782018120f0202004018000181208010040a0d703025a80404120040180001812040400802d374e818a40902020040180007c0c090200802117030241e6d0202004018030241e04040ec04018030241e042602004018030e0120404008021d81c81812040400a5a018000181204041b804017032c45a090202004018000240808010041a0070001812041f020041a7
  | 8, 1, 2 => 0xc818120404008021d8000e40c180202004017509840c090202004018001840c0902020021d7000185a090200802117000180808010043a0d7000000c09020082011600148120404008020070001812360202004017000181204040043ab870001812040400802d1700018120404008029c7000181284020080211703024083e04008020d8031505a0902020040180314812a50202004018
  | 8, 1, 3 => 0x30246c0f02020040180f81812a5020200401800018120401004227c700018120404198040171c818120404008021d80314812041f0200401830818300902020040180001812043e80802117140181204041200401800018a4090400802057000000c0404008020d6000181204010d402117002440c090202004017000e432090202004017308181204041200401800018120404008027e7
  | 8, 1, 4 => 0xc090202054026000181e0404008020d70001812040400802947030254a040400802118828e40c0902020040183081812040400802888000000c2d02020780164e8185a090202004018002740c0902020041074e8181204040080211803060120404008021d84e818128402020040180001924090202004017002840c090202004017030b412040442004018000000c0902020021d6
  | 8, 1, 5 => 0x1812040412c0401700018120f02020021d7002bc0c0902020040170f818120404008780180f81812041f02004018000b41204040080200700000120404008200060007c0c090400802057033605a09020200401800024080801004220074e8181204040086a018000000c09020f86a01600018300902020040170002508040400802007030b412a502020040180001812a50202004107
  | 8, 1, 6 => 0x1812041f02004107000181204010043a117000185a09040080205703025080404008780180302508041f02004018000000c0904008200561c818120f0202004018030e01204260200401800018120404008028870001812080100422057000240808010d402007030241e040412004018001840c0902008021170001962090202004017601840c09020200401803248120f0202004018
  | 8, 1, 7 => 0x4f07c0c09020200401800018084c04008020d700018120404008026774e818124e0202004018000000c090200802116002740c180481004017580e40c090202004018003000c090202004017000185a09020200416703025a8a50202004018000181208010d40205700018a80902020040170001812040100422767030b412041f0200401803060120f02020040180001812040400878107
  | 8, 1, 8 => 0xf818120404008020d800018120f02008021171c818120426020040180001812040442004017820640c0902020040184e818120404008021d83081812a50202004018000181204040ec021d700018120426020021d700018ee090202004017000000c0902020cc0260c8181204040ec040180c818120426020040183081812040406c040180001812040425804017032d0a4090202004018
  | 8, 1, 9 => 0x180808010041a9c70001812040400802bb73081812041f0200401800019b009020200401700018120404008200d700018700404008020d700018120f020086a017001840c09040080205703025080404008020d80046c0c090202004017000240808010043a0070c8181204041b80401803060120426020040180001812b702020040170001812040406c04017000185a090202090017
  | 8, 1, 10 => 0x30e030090202004018000640c0404008020d70001812041d808021170001812042600802117030b4a40902020040180001812041f02004017488640c09020200401803148120404008021181c818700902020040180001812aa0202004017030e0120404120040184e818120f02020040180001812045382004017032487009020200401800018700902020021d7000181208010043a057
  | 8, 1, 11 => 0x1c818120404008027e8031481204040086a0180001812040400802f77000000c04040043a0d6000241e040400802007
  | 9, 0, 0 => 0x180808010041ac061c024080801005c0c0902020760200b81812042602004017030241e040400802e000302408080100580c090202004010eb9840c090202004017030240808010d402e0616824080801005c0006048101002083018120404008021170302508040400802e1f03024080801005c0c5204810100200b818120404008020d7
  | 9, 0, 1 => 0x30240808010f002e06048107c0801005c000604820040102b00012040400802006030254a040400802e9d03024080801005c000604810040108b018300902020040171c81812040400802e0604810104801005c00060481010010eb0640c090202004017
  | 10, 0, 0 => 0xc090202004016
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0x1c700007e3ffe0000000000ffffffc0007ff0000003fff800fffe0000ff803f001f800f07e30f01c7380e71b001ffffffffff
  | 0, 1 => 0x1e003fffffc0fe007c00ffe0ffe0003ffffff0001c700007e30fe1ff3f0ff1f0fe1f83f0f81c001fffc000000001e003f007fc
  | 0, 2 => 0x1e0000000000001c700007030fe1c73f0ff1f00000038007180000003ffff180001c000007e3ffe1ffc0ff803f0fe38c7f18e4
  | 0, 3 => 0xffe1c7380e71b0001c700007e30ffe07ff0f81c000000380e71800000000007e00001c0380071bffe0003fff800001fffff007fc
  | 0, 4 => 0x1f80000703f01e3807f00e400000000f0000001e0000007e0f001f800f07fffffe000000000f0fe0007f18e400000038007f8
  | 0, 5 => 0xf01c7380e71bf0e1f800f1fe3f01fffc0f07e30001ff00000000ffe003f0f81c0f01c7380e7fb0f01c7380e7fbffe1ff38fe7fb
  | 0, 6 => 0xffe1ffc0f0003f01ff83ffffff00000000007e00fe0003f0f81c0f01fff80e71bf0fe0007f18e4f001ff00f07e30f1e073f0f81c
  | 0, 7 => 0xf0fe38c7f1804f01ff83ff07fff001ffc0f07e30001f80000000001e000000000ffe00000ff803ffffffc000000001fffffff800
  | 0, 8 => 0xffe00000007e0f0fe00c7f18e4f0fe38c0f00e0ffe1ffc0ff800f01e38c0f00e0ffffffc0007e30001f800007e30001c000f07e3
  | 0, 9 => 0x1f80000000001e0000000000f01c73f0e7fb0f1fc73f0e7ff0000003f00718001fffc0007ff001e38c7f18e4ff01ff38fe7fb
  | 0, 10 => 0xffe003f0f81cf001f800f00000f01c73f0e7fff01ffffff07fffffe3fffff81c0f1ffff80e71b0001c700000000f01c7000e003
  | 0, 11 => 0x1e003f007fc0001f800f07030001c700000000000003fff81cf0e1f8c0f1fe30fe1c7f80e71bffe1ffc000003f0e1f800f07e7
  | 0, 12 => 0xffe00000007ff0f01ff380e71b0000003fffff80f01c7f80ff1b0ffe07ff0f8000f01c73f0e71bffe1f800f07e30001f80000000
  | 0, 13 => 0xf0e1f8c0f07e30000003f00000001e000000000f01e38c7f18e00f01ff380e71bffe1c7380e7fb0f01ff380e7fb0000000000000
  | 0, 14 => 0xffffffc0ff8030001ffc000000001e003f007fff0fe3807f00e40fe1c7f80ff1b0f1e073f0e01c0f01fff80e71b0f01ff380e71b
  | 0, 15 => 0xf1e07ff0f8180000003ffffffffe1ffc0fffe3f001f800f0003ffe1ff00fe0030fe1c7380ff1b0fe1c73f0ff1bf01e3807f18e4
  | 1, 0 => 0xf0fe38c0f1800ffe0003fffffc0fe1c7380e71f0f01c73ffff1b0f01c73f0ff1ff001ffc0f07e3f001f8c0f1fe30fe007c00f800
  | 1, 1 => 0xf01e38c7f00e40f1e07ff0e01cf0fe38c7f1800001e000000000f0000000f07e000000038007f80001fffffffff001e07ff0f81c
  | 1, 2 => 0xf001ff00f07e3001e0000000000f01c7380e7fff0fe38c0000e4001fffc000003001fffffffffcffe1c73ffff1b001e00ff01ffc
  | 1, 3 => 0xffe1ff380e71bffffc73f0e7fffffe003f007fc0000003f007fcf0000000f07e30ffe073f0e01cf001c000007e3001e003f0fffc
  | 1, 4 => 0x1ff83f007fcf01fffc0f07fff001f83ffffe30001c7380e703f01fffc0f0003001e003800718fffff83ff07fff001ffc0f0003
  | 1, 5 => 0xffffffff007fc0ffe07c000000001fffff0f81c0001c000f0703ffe1fff8fff1bffe1ffffff803ffe1f80000000f0e038c0f1800
  | 1, 6 => 0x3ffffe0ffffffffff800001fffc0007e00f1fffff0e7ff001ff83fffffc0f00003f0e7ffff1ffff8fe7fbffffffc0f07e3
  | 1, 7 => 0x1c7380071bffe1ff3fffffbffe0003fff800001e07ff0001c0ffe07c00001c001e003f0f81c0001c0380e71b001e07c000000
  | 1, 8 => 0xffe003f0001cfffff83ffffff00000000007ff001e003fff81cf001f83ff07ff0f1fc73ffffff0fe0003f0f800ffe1f83ffffe3
  | 1, 9 => 0x1e003f00000001fffc0ff803fffff800f07e3fffe003f00000f01ff800f07e3001e003fff800fffffffffff1bffe0003f00718
  | 1, 10 => 0xf001f800f07e30000003fffffc0f0000380e718ff01ff3fffffb0001ffc0ff803fffe003f0001c00fe00c701804ffe1f800f0003
  | 1, 11 => 0xf1ffff80e7fb0001ffc0ff800f01e003ff07ff0fe0003fff81c000038c0f1800ffe0003f007fcffffffffffffcf01ffffffffe3
  | 1, 12 => 0xf01ffc00e003f000003ff07fff000003ffffe3ffffc73ffffff0f1fc7380e71bfffe07c000000001e003f0000000000000f07e0
  | 1, 13 => 0xf001f83fff803fffff83f007fc0000003f0f81c001e003ffff18001e07fffffffffe00000ff800f001c000007030f1ffffffff1b
  | 1, 14 => 0xf0e00007f18e40f01c7380e0000f01c73fffffb001e07c00001c0001f800007e0f001f83ffffff0001ffc0000030fe007c000000
  | 1, 15 => 0xfe000000001cffe1c7000e003ff01c738fe7fbff1ffffffe7fff0000000007e000000007f18e40f01c700007030001f800f0000
  | 2, 0 => 0xffe1fff80e71bffe1f800f0003fffffff80e71bfffe003fffffcfffe003f007ff0f01c73ffffffffe0003f007fcff1fff3ffe7ff
  | 2, 1 => 0xfe007380e018ffe1ffc000000ffe00000f07e3000007c00f8000f1fc73ffff1b001e07ffff81cf001ffc0fffe3001e0000007e0
  | 2, 2 => 0xf01c0380071bffffffc000003001e00c701804001e003fffffff01ff83ffffe3001e07ff0f800001fffff0001cffe0003ffffe0
  | 2, 3 => 0x3fffffcf001f800ff8030f01ff3ffff1b0001f83fff800ffe1ffc0ff803f01e0000007e0fffe003fff800ffe1c7380e7ff
  | 2, 4 => 0xf0000000f00000f00073f0f8180f1ffff80e7ff00e0000701804f0e00000000e400000000f07e00000003ffffe0ffe00000f07e3
  | 2, 5 => 0x1fffffff81fffe00038007f8f001f800000000001ffffff8000f1fc7ff0ff1f0f1e07f80e018fffe0000007e0ffe0000000003
  | 2, 6 => 0xfffffffffffe3fffe003800718001e003f0001cffffffff0e7ff0000003f007e00001ffffff803ffe1ffc0007ff001ffffffffe0
  | 2, 7 => 0x1ff80000000f000003ffffe3001fffff007fff01ffffffffff001e07ff007fc00000000ff803ffffc7380e71b0f1fc7f80e71b
  | 2, 8 => 0xffe00000007ffff1fff3ffffff001e0000f07e00f1ffffffffff001e38c0000e40f01c700ff803f0000000f0000001e07ff0fffc
  | 2, 9 => 0xffffffc0007e0001e003fff800001e003f00000ffe1ffc0000000ffe003f0fffc0000003ffffffffe0003f0f81cffe1f800f07ff
  | 2, 10 => 0x1fc700000000fe000000f800f0e00000f1800f0e038c000000ffe000380e71bffe1ffc000003001e07ffff8000f00003ffff1b
  | 2, 11 => 0x1f800f0000001e003ffffe0ffe1ffc0f07e3ff1fffffffffb0f01fff8fff1bffe1f83fff800fffffffff07ffffffff3ffe7ff
  | 2, 12 => 0xfffffff8fe7fb001fffc0007ff00fe00c000004ffe0003f007e0ff000038fe7fb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3907cf19367ebfff124a489496bbb76d80006de4448927fff921555e49129b24bf105f809f27e31f03c7381e71b000edb5b76b69
  | 0, 1 => 0x667edb7fffffd2cc44ec92dfe07760002dbb5b7390fdf5b76feb9f67ff3c5f75f8665f82449254889fffd244a48223e493f207fc
  | 0, 2 => 0x667edb76cdedc1903c7181670b1f63c73c1f71f2232413c0079c667ad37ffffbd3105c809327e3ddc1b6c0df803e0fc38c7e18e4
  | 0, 3 => 0xfff3e7bc9f79fb997ef99367eb0efa07f60d81c6672c33c9f79d2234482d207f41303c1381271bfff9b6ffffdb7aabfffff64ffc
  | 0, 4 => 0x9105f80852743e03c3807e00e44448927fff921223e493f207fcf105f809f27e3ffff6db6896de607c0807a10e42236493d207fc
  | 0, 5 => 0x9f9bf7fa5ef1bf145f809f37e3f99fffdbf6feb8807ff10442480efa07f60d81c3f07cf393e7fb3f37cf3d3e7fffff7ffbdff7ff
  | 0, 6 => 0xddc1b6c0df803f77ffb7ffffff20044809207e006600024090149f83f7f85ef1be0fc38c7e18e4f90fff5bf6feb0e7a07760d81c
  | 0, 7 => 0xc0f830c6c1804f33ff93ff27fff985fec9f6fe38005f80040240001e491200248554000009b003fffffff6cdedeccdfffffffb69
  | 0, 8 => 0xfff56cada97f660f800c7a18a4e0fc38c7e18e4ddc1b6c0df803e09c38c3e08e0bbb76d80006deb105f809727e37105d809f27e3
  | 0, 9 => 0x800dfa5244a40889f6d92002483f0fcf3f3e7fb3f3fcf3f3e7ff020a413f207380006490000248000c184360860ff07ff39fe7fb
  | 0, 10 => 0x67a01360901cf105f809f27e33f23c73d3e7bffbbffffff6fffcefa37f6cd81c9f9ffffa5ef5b080bd75244a081d03c7101e20b
  | 0, 11 => 0xaabfffff64ffcd105f809f27638893e790042084448927fff921f1c5f8c9f3fe31f83c7b81e71b9981248000002f125f809f27e7
  | 0, 12 => 0x33200000004969f07ff385e75b664edb7fffff91f03c7781ef1b0efa07f60d81c3f3bc73f3e7bffff5fcadfb7f78895fc8040240
  | 0, 13 => 0xf185f889f27e32238003f205b4001edb5244a48e0dc38c7e18e09f97ffb85e75bfff7efbdbf7ffbf07ff397e7fb8899b6d244800
  | 0, 14 => 0xdddfffd2dfa4b8881b6c044800223e493f207fce0fc3887e10e41fc3c7f81ff1b0e3a07360c01c1f03c7381e71b9f0fff7a5ef5b
  | 0, 15 => 0xeda07f60d8180000000932121fdc5fec9fffe3d101b000d2003ddc1b680df0031f43c7381f71b1ffbc7fe1ff1fe07c3847e18e4
  | 1, 0 => 0xc0dc38c2c18407760002dbb5b71f23c7381e71f5f4bd77ffff3b1f03c7381e71bf105f809f27e3f105f849f2fe30cc006c00d800
  | 1, 1 => 0xe0bc38c7e08e40eba07f60c81ce0fc38c7e18e4889fffd244a48f105f809f27e322064939207f80000924976921000a035204808
  | 1, 2 => 0xf997ff99f67eb223e4936006dc1f03c7381e71ba0b42880000c4889fffd244a48eeffffffffffdfffbf7fffffbf223e497f20ffc
  | 1, 3 => 0xfff7ffbcdf7dfffffefbfbf7ffffff6dbfa97fe2220002d205b471000009b25a30efa07b60d01cf105e809b27e3223e493f207fc
  | 1, 4 => 0xa23ff93f607fcf107f909f27ebf54dfa7ffffe31d03c7381e70bd99fffd2d6a4b021e493a00758fffffdbffb7ffd981b6c0d6803
  | 1, 5 => 0xffffffffedffe0efa07f60d81c889fffd244a485101d009f2723dfc3f7f8dff1bddc9b6ffff923fff5fca4c96d6c0c030c0c1800
  | 1, 6 => 0x644cda7ffffe1fffffffffffffa89fffdb64fe8bfbfffff7efffe67ffb7fffffd3720002d3a5b7ff9ffffbfeffbfffffffffffff
  | 1, 7 => 0x1b03c7381671bfffffffffffff7760002dbb5b70aba07f60481c0ab205800001c067a03760d81c1703c3381e71b089a07d204808
  | 1, 8 => 0xefa05b60901cfffffffffffff0000000000000467a937fff93df325f82df27f77f7fdf7ffffff0ef806f60d814fffdfeffffff7
  | 1, 9 => 0x223e493f207fc889fffd256a49fffffdbffb7ffffff6dbfa97fef11ff91bf27eb445edb7fffb69ffffffffffffffffb65bfa97be
  | 1, 10 => 0xf99dfedbf6fe36660002dbb5b51f03c7381e71bff4fff7fffffb0000924056801fffb25b68949e00f800c601804fff1b4a4db497
  | 1, 11 => 0xbf9ffffb7effbccc1b6c0df801733e493fb27ff4668927fff93500001040408007760002da95b6ffffffffffffffddffffffffeb
  | 1, 12 => 0x9d81b6c05e8037320002db25b77548927fffda3fffffffffffff1f1fcf3a1e75bfffb27f68dc9e001e493f203686674d82dfb7f5
  | 1, 13 => 0xd549b27fff923fffffdbfe97fe0000000000000465edb7ffff79000a035b36929ddc1b6c0df803f101e00892783dfdffffffff7b
  | 1, 14 => 0x60600005a10a41f03c7381e71b7f4fdf7fffffb0002010000008a005f809607e0f105f809f27e300000000000000880048000000
  | 1, 15 => 0x220000000014ddc1a6809f0037f03c739be7bbffbffffffeffff1056809a07e200000001200201f03c7381e71bc005f809f2361
  | 2, 0 => 0x9f83e7b81e71bddc1b480db003fffffffedffdffffffffffffff333e493f207fe1f03c7393e73bfff124ada95b6ff3fff3ffe7ff
  | 2, 1 => 0xef207b40d01cddc1b6c0cd8027760002dbb5b700000240048005f5fdf7ffff7b444a937fff929f105fa49f6fe3201e491b207e8
  | 2, 2 => 0x1f03c5381a71b999fffd244a4a0008004200800223e493f327fdf55ffb7ffffeb0cda07f60d8088abffff644a5cfffdfeffffff7
  | 2, 3 => 0x6668927fffdb5d541b240df803df4fff7ffff7bc44dfa7fffb61fff1b6e4dfc97f99f6d9ba07eafffffffffffff3f23c7381e79f
  | 2, 4 => 0xf101b009f25a30e4a07760d8181f07cf381e75b006000040100420200000000846004d809f27e1667cda7fffff5fff124adbb5b7
  | 2, 5 => 0xa935256809fff76dbda97fef105f800c06c2ccc9b6ffff9211f0bc77a1ef1b0e9a07f20c818ffff6dbfa97fe1100000000002
  | 2, 6 => 0xfffffffffffffffff6dbe897de023a01360001cfffffffffffff200c483f207e04448927fff921bba1248000496ecdffffffffe9
  | 2, 7 => 0x801ff912402487540002dbb5a3223e493f207fcfffffffffffff2abe4fff24ffc0000000012001ffffefbe9f7df1f9bc7fa1ef1b
  | 2, 8 => 0xfff124a489496ff7fff7ffffff601edb5bf6fe9fffffffffffff00040800000405d419640df803f999b6dbf6da3223e4b7f24ffc
  | 2, 9 => 0xffffffffedffe667edb7fffffdccdf6dbfa9368fff1b6e4cdc96267e493f297fc4448927fff921fff124a489496f325f809f27f7
  | 2, 10 => 0x81fcf12042480440000009000404000008100080802080000007760002c9b597fff124a4894964cda97ffff9295740002dbb533
  | 2, 11 => 0xccd5fcadfb361645edb7ffffe9f985fc89f27e3ffdfffffffffb1f03d7785ef1bfffdfeffffff7fffffffffffffffffffbfff7ff
  | 2, 12 => 0xfffffffffffff889fffd244a4800b0008000004fffd6cbfa97f677000029ba5b3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 357 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 357 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 357 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 357 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 38
  | 6 => 1190
  | 7 => 3300
  | 8 => 827
  | 9 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf8712c71f6058bb0ef739596e724010fe58e43f5e52b3b7ae1656550e01056e3d9359145d3ed4a53d38df7ebcb90ba12cab0a07bc898c82ac8373744bd9d869fbc44dfb09fe3271c98073df48022fd1e767bbec77183152c647f66f95e81508e583861c85464d7de4d0bc2944a9da6f6434d08e141909ef93cf59fa7317ecfd01f6103eb1c7096b115758ed20c64472b0a5f756501bc44c7
  | 6, 0 => 0x9c7e6450929baf608fb38c108d7f62e08c0717608a115d808816f3c087ab52b082bad3707fdaf1307e8a2d707c7ef30079b382407522af6072b87450728c521070b6e2706a037c5067fb8c5064e55dd06405c6c063eb56905fcea2e05f3752405c54fb8055b34bd0558271f04cb16cb04b2efae04ab0cbb0496165b0484aa6f043b3177040a45e903e97c2003e8417903e31e5603df1df803c14c9203a9ed5e0397b9a6036fb9260324a24a02ed76e002e58f2b0276619a0263ceef0220ce8a021a88b701ed2ce501ecab3701c3bc7d01925d2d0188392a0164ad4a0161a3b7014ff8f20143d971012097fc00bf18a700b936850068a47a00598859003a36ad
  | 6, 1 => 0x19151d4818e35781183d5a6b17ba9f9317a19b701790729317802805177c24c61754c6fb1728727c16f8a2b716dee14316bb4fdc164cdf491636356e158d7e83156c1159155c002a1447a38e14230f8813f2ead7136dfca2134452dd131a19d7130d7934130ce20712cb0a321263f20b1242351f121188c01206649d1169233710febd5510d1afae10c1f73d0fd7ae9a0fd49d440fb71aff0f9a1f1c0efa2d4c0eef69de0e79a70c0e556da20e33c7b90e2146200e117a380dc001ce0d9371530d892b870d587b960d239a210cf9cfce0cea3ee90cdf040e0c3154750bd88d5a0b733dba0ae213d90ab80c670ab1918c0a72df130a247bf209fa4f0909ec0540
  | 6, 2 => 0x277c494d27712a12275b920526d20e7c26974f9b267b850c2608ac4425fe2e6a259d79a62591c76d254f633224fc96af24f7fe9d24b8a0c52402d8e523941cb923631553232f66fe227c8dde220c1d1321f40ce021d51a7e21bbc860219bbe5021615074215a0dca2044490c201177211ff2102c1fe4977d1fde28751fd528dc1fb9ae091ee09f6b1eb46e121e69b5e51e4279271e0b9a8c1dccc0fc1dca93a51db7f4151daf23d21d5b97f41d4bb1b41d4a39ee1d1f404e1ce1e0191cc6354b1c89f04f1c7d6d301c70d18a1c660f9a1b4d26fd1b45c8371b32c92d1afd64681af499641af254461ae554351aace10f1a97ec0a1a46ab79196ca7cb1916829d
  | 6, 3 => 0x3605cedd35c6228235618e44351634a534e8a54934d8372634d2fb3134bd92e334b9a36934ab51283490825e347e791334702ab834666b693413439d340c0ddf33d88edc339c646f339958133373b9c9328f4bb1327ea903324f851831b943cb317f201c316f6ac9313b8def31181690302977a02fc8ff322f63aa312f422ef02ee5b6912ed593102e8b01f82e6a101f2e24c0572dccd9ee2dc29dee2daaeabe2d91b8f02d8a3db72d254c882cf5eb502ca7cc942c6ef2492c54b9482bb1945f2babd44f2b6a58a12b0c8fac2b0af04f2ab3b9702a8427f029c07ba3298caa252954c2c82916daf828edfff128da21d628ad05e62884ead12868c67527bf8f03
  | 6, 4 => 0x43cfd02243aebfc643a66a4d43a5743a42d4bebe42ad9c65428c883442655de9421e5f3741d30c744195714b41826078417a81cf416f62944157fc2540405d433f27a1e03f2774f63f25fd303efccea83e90df733e74c7453e4e12dd3e1d34483e12c7723e06978e3df477883de8144d3dcc21b53d95aefa3d33f2403d22d0e43d09a9933cf74d003ce2c1c13ccb55323cc117773c97b1a23c80a6b73be6efd13bcc4b8e3b54313b3af777873a9e38733a4c498939fb5db839efa32739ec9a3e39d7878039b487b639b2d81e39a77766394fcac6393630d938ec4e9938e964b6388f751d387e2374384a469a382bf0e737dd2d72379c2fd2379a7acf37471223
  | 6, 5 => 0x52de306d5207ee23518ce16f51551b20514a18ff50fbe2dd50ca877f508cbf0e504483b24fe790584fde0d8b4fb16c0a4faa861b4f780cbc4f6d7c324ee4194c4eade3db4e8a104e4e838fd64e2b60a64e0bed094dd066a24dc98a5c4d370fc74d35b9f34cee0e5b4cd1cab54ccbf8324c9a3db04c8dc35e4c4a84764bef001a4bcf77c24ba07d3a4ba0153e4988d31c497e06634972e7284971ec70496ab95a48facd01489256eb48893a7a4802432547f0c1ec47b02abb47a70187476d8aaf469464074671e38e464e8eec4622d06e45f7fc1c45e1f0ef45a6371f456b35304559780a4546b16c451a7cea450b2a404503f0ff44aedc314459c9ea441ceac0
  | 6, 6 => 0x61a85c2561a7cd2f615f474961335c806108626f60dc4fec60d4e8f560c081b76082c80d60508a875fced2ec5f513ba35f4a5e6d5eace9fa5e671c3d5e46b5315e455ae35e08a1fa5ded4f685daae2ad5da858db5d97b4845d6eca4c5d2ff47d5cbd0c445c95a1805bf4fbf45ba9e2845b3f5d3b5b18a40e5af745555ae31dc35ab6fb955a1ab8765a12d7a259fa5b285918aad9590d64085904cc1958bcfd235896ffd4580f364f5803963e579bceaf5737fc8656b04e3b5674131e5629f48555c77a4a55a88e455597600d556ed509553af82f552c6fe954703f9a54472c41540379e853f677f353c86972539da6c4537ed5f9532cafce5321809253010dd2
  | 6, 7 => 0x701d6163701232276fcee2026f8372c46f700aa16f5d27846f4713b76f1ad6b56e95cbe46e92c66f6e92794f6e8f62fd6e8b596f6e6707666d96c7aa6d82585f6d7385ff6d601cda6d5d4dc16d36bf876d095a736ceb68816cb379da6cad05f76c56b28e6c4f95f06bf0de9e6ad03c0a6a53a82a6a2d8b9a6a1cc2606a10d72669f50b9369a151a269904ec9698d51ba6951f91168746304686695f668553d8b68333a56680c1e0a67bb5db467ae2a0667a1484c6796f16a6769982f67353b4c671baeba66fd441266c587c4661467a165fcb67365b9e48e6555a33e6553f23b653d59ad6539ae4665333af364883e93645a29d4635e23ba625aa88161da81d3
  | 6, 8 => 0x7f16dd7e7ef826717eb988177e86d6887e5f1b2a7dffcae67d85a5c67d7c07117d5bca797cdf2d337c7dc9d27be36d2d7be1d5977b7902c07b3cbbc67ab6d2f37a98c0657a6f5a907a58eed979df62e1797791f17955631779384be079010d89787c221077865981777e4039772d50a87720ead27711319d76ff6e9f76f1123b76c060257692efcb7658642675e10f4b759e1ba87575c01175319faa74e32b4f74ca074b7484140c74823eaa74391d8f73e2a07373c2328573a2734c73a019677397e23873706ce4736aa94c73393732731db15672ef6dca72c2da0e72afe01472556a45722046f471740d5d710c439970b2846f706f878e7065cd797030e995
  | 6, 9 => 0x8c2aa94d8c29bc6e8c0b884a8c0b847c8c0445a08bcc4db38bb7d9d58bb335ec8b92aa578b7b53878b5e4aef8a7c2f128a7b5e8b8a7a9db88a5041d08a44b6498a34f76c8a19a66b89f5a01189ea70d589a720b08989ed488971fa638953a5b989356632891bddfe88c9cac98888c9e7886b341d885b30ab882726198825b57d87846d878781cbe3875d8dfa8755af5187191cef863bad74863a88bf85d6dadd85226f7c850ad51384fccbd1848abfbc8478c23d842637da83ee054e83a276fb8341e6cc832e4de4832dfa39831f913a8305193682f225d8827719248239a166823172d881ba68ab818d76af814c780080ac2c2b808545537fea7edb7f85c0f1
  | 6, 10 => 0x9a7db8a69a75c6029a6d4a6e99d2048499b1d74299b1087899a6206c995a037b98de806e97e1941497b19c5697a7848897a1dd8c972a7c9e966d671f9669206d9602e23c95d3b895959d340c9579562a94626ebc944b7002944258589436e1fb94247d1f941ba7d693f1ac0093a4b7de93637b899312fe4b92f9ae4292a33050928ecd3d927cc259926671a6925f534a923c700191db2e50919631ea9172f03f915efa7b91567ee79138eac690f9298090dd9c269042008c903fdfb98fb5df208f9e4d1a8f85af878f66dace8f346e288e33b0768e00aec78de4435a8daed1228d46de9a8d2a1b628d25bf088ceac1a68cdd875f8cb8c27c8c95ff338c810a2e
  | 6, 11 => 0xa99e55f1a98398f3a9675b96a9262211a91e50d6a9144644a8fc3611a8bcff48a89a1b07a87024eaa868bc09a8636d96a862aa31a82bb8c1a82b5118a8207922a801fc3aa7ed6f8ea7b55ee0a79123cfa76c1020a76b4f4da747bb54a73e6d1da6ff52c9a6e2dcada6c98f34a679a082a6768364a65948dca6069ca6a5e3c6f8a5dc844ea58ce0efa54be240a4e0dc78a4c3d7bca463c125a43b8d1da409ce84a3fa029ca37c3976a2c78c72a270cf02a1ba0f55a1a7b70aa1693c21a1310022a11d0016a0bf761da019fb329f7d33079f67cab99f51054a9ec89f899eb63d339e2ae31c9dca5ceb9d027c899ce633969cdd57e49afff91c9af07c7b9aa49e80
  | 6, 12 => 0xb6f5e1bcb6de4355b5e1a8aeb5da9890b5a42555b5754c53b55ace8db547dc24b53fea7ab51f585cb4eec18db4a112c3b49266e8b483280bb4081b57b3c98677b3b54960b2d68814b2b6bf1cb2a179deb28ea75cb241c4d4b22b98efb219bac1b19a0d8cb0a69a8eb092519eb06e2521b04c36d4b03ee8f2b03b1c5fb0366a03b02ed5acaff728eeafe72911afdc09d6aef48801aeedd7e2aecbdfe5ae7a07f8ae4fac10ae31bdffae0e0b74ade9db15ade74b8cade008e2ad8897e9ad03e4aeaceb3cf9acc93509ac670bebac2fa929ac251fbdabd8c14babb4b74eabad6f49ab99d814ab6e7098ab66b3b5aae6e9b2aab748ddaa8b22c8aa79f4fca9d951ea
  | 6, 13 => 0xc389fac9c345d1f0c34137aac2ef1902c2d474bfc2c4a37bc2ac7812c25f196dc25e6102c2113f09c20d7555c1f2a3d0c1c5ae3cc176fd74c174145cc1181ed6c0c50a43c0c020cbc0b40aacc0920075c060a091c021bcacbfb71b14bf2420eebf239738bf1a8222bf131bf8beff635cbefce039be358117be32f81abe157cabbdd81e3ebd7f55ebbd6bb6a7bd5f6596bd32357dbd15572dbcd131e9bccc3fbdbc9355e2bc7ab78bbc1cc162bbc1cc9abba463c7bb95a876bb3a4e15bb2650b0bae3eb25baba43b0ba5bfb4eba52bbc1ba0e68efb9ef37f4b9ba2042b98347cab94a0d05b931e345b8d1ed15b8a251f7b848deaeb749d50ab711908ab7078743
  | 6, 14 => 0xcd258c51cd0c1883cce06379ccdee683ccb78401cca6c8e3cc8b27d8cc7d11c5cc65d811cc22a61bcbb7367dcbb266b0cb58071bcb4ad41ccb1fda0bcafebd09caf6822ccad7f953cac76b82caae937eca98b374ca67c116ca646773ca58b31cca535851c9c932d0c98bec95c96d19adc9683370c943a257c91c2e00c885b61fc82d8d10c827eabec81312a9c7dbf01bc7807e31c77b2eadc70ef804c6ffa83dc6f45050c6cf0ce5c6a173b7c621d4a3c5fd5fd8c5fd5e6bc5c9a184c5981038c54fc1a1c529e424c51c6a56c4fa9fa4c4f23cc7c4e6d6e9c4800e6fc45234f2c4494e70c4229849c41d9437c4183bc8c4175bbdc411d2c4c3b3b1e9c39deb8f
  | 6, 15 => 0xdcab40e7dc97cb96dc71d337dc5bb5ccdbe06c38db7868cbdaaf4034da61adb1da50db74d9f9fb5ad9c2dd0ad9a47bd8d94b064dd8e73d97d8e66236d8a9f0ebd8886d67d7f56e8fd776eff8d73fe883d7378e82d666a11bd5bd946ad5910ca2d521d7f4d4d1b38dd4cef92dd4a4b519d46ed2a2d43a869fd435d443d3ef1c24d3ca8f6fd34fca6fd3315ec6d316ce88d2b65212d2a224bdd2746b7bd267ec07d26659abd24da9f0d2267892d2033f2bd1c5a1a2d19500a4d0dc6e55d0afa6ded070eebfd02b6f52cfe19cc8cfd82b8bcf994254cf57e870cf54d149cea4f84bce8f36dcce513842cdbbce3fcda7723ecd830333cd736896cd2f9a87cd2cb4f0
  | 6, 16 => 0xeaf3f912ea0efe2fe9fcca18e9fb5bbbe9977a78e92f85eae9242fe1e91e319ce9153832e8fa658ee8c56f10e8b6d76de8afba31e84e6044e848b8b0e803160be7fc86c1e7fb49e7e7bbed33e78cb9a4e7896509e75e9919e71abdcee707d935e6f065a2e6ef03d2e6e88ecce6cc8719e68fcdb0e65dcb42e6163fdce60cdf95e5bd2872e59b1a55e59a4bdce57667b4e54ede62e4dee232e49e7aafe4514970e3d70c28e3ccd4f1e3a08676e3498518e3128638e3085b7fe2c7d167e2ba5319e267bab8e24eeb9de1ff34ede1fd7feee0f1cc48e0db269ee0b33483e0a44614e073db1ddff51ae1dfe04b27dfcb9e8cdf32a9a1ddd2d6dedd82b20add57959d
  | 6, 17 => 0xf79d8584f790e489f736f65bf6d03a18f6b5bc52f69881caf65e2a99f61c3072f5ece40cf5e4fda0f5dedc51f5bd6a64f599f692f5399ee7f4e021c3f4891873f477dc2af446d4bcf3ef80fbf3ea2c49f3d718b8f3803ce8f35752b0f314027af2a12b09f26d0e7bf237bfbbf1ecc207f1dfc445f1d39cfff1b74c4bf1b3eecdf1954d76f1750596f1224bbaf10e39abf0e024ecf09e1a1af032e88cefbff551efa703a7ef959e75ef0d77c7ef014f93eef5ec6cee919c2bee8b3de7ee807901ee801eacee2ecf51ee297679ee0895d9edec1ea2eddb106dedbed1ffed6437e2ed2e81dced29d796ec4582deec31097aec127ce9ebe74499ebacee1deb9e1ad9
  | 6, 18 => 0xff93d40bfe9cb331fe9be3d6fe8511c5fe45af06fdf9659afdf4a2a0fdbc5e20fd847527fcf71076fceac4e6fce5cc76fccdb276fca4f3f1fc813e75fc19d2b4fbba43c9fbafc72cfbada986fb8a67dbfb8694d5fb650da4fb301086fb10cafdfaca5bb6fab503d2fab15c18fa316b9af9e348d9f94acfaef8e255aaf8b52b37f8af1b5bf8a1b960f86f02c3f86a8a06f85db49af812c801
  | 7, 0 => 0x5241a2504fa6d9d04f5e95404ddb57304dbe27c04c05c3504b2efae0499b2c1047e8d1504715e16046f3483046cf47e043d33b9042978390402104d03ef618d03e0152903afd081039a82b7037feef90371beab0342ee7a0335143e0331cac602fbbdeb02e42d5302db817802d338cd02b98421028e4848028c367e026419aa02463e47023de7c80229321f021bff8a020343d901c0e86001c0cf2f01be086c01b60d15019f51af019520ef018e690b016d7b820129179e01271ba701189fc601185c610118105d0111e89a01035fe800f26ece00d64fc300bcc88900aa5719009978f50048bc1c00400e47002f4827001c45a100161144001528ba0010041b
  | 7, 1 => 0x9bad191098a34cd097e4be1097b206e09691cef096465950958e6e8094b711c094a91aa093db6800931d26309309eed08f88e9108cb9ce108c0717608bd92c008a584ed0895d519088ec9d5087d4564087547000828fed7081475360812e9d2080ece3a08028ac807cb813407c8d1c207c6446507a1618d07a0920907983db607540f08074e4c28074e33b207493bb1073325e0072330e4071ebcc606e2e06806d33f7406d133fa06b4747606a947f10694c2350674bcee0672c3e8065df0bb0626d8910613f48205f6b71805dba0bf05c6c8a205b8ad5a0573298d056af0ba0567fa510564049705560707055450540544cdf60533fba60529ce7f0524aa2c
  | 7, 2 => 0xf250b2c0f232de10f1d523d0ed51c0e0ed4fd100ecd7e060eabbbcd0e8ac5720e68f5ce0e6668d60e6190cb0e61175a0e41de8b0e26dbd90dda1f680dcca99c0db3a33c0db338d30d52fdb80d4b6ee40d3c03aa0d37803a0d359d660d31a8270d152e4a0d11308e0cd494d50cd408630cbb9b490c9328990c7d955a0c76b2fc0c7515ce0c10da480bb355150ba8a9e60b8bbf6b0b87a54f0b70e1e80b66943c0b5d6d290b56d81a0b2d9dd90b236e970b2284d00b0d46330afaed940ae8e6460ae213d90accf95f0acc9fe20a9fa8ca0a9cd3050a75aa570a4a18090a49c2db0a3a77c00a2d480b0a1c88f40a0eeb570a01adfb09e0494209d69a7109ca1cde
  | 7, 3 => 0x14b7efae14afea85147387c81460b592144ddb3d14445611141f8fdd1419704e13fa1fdd13f695b113f3fba013e9376613e34d8013b478a213ad7a42139e8f96138bc72e1383ce791345c7c513181fe3130e3cd912ecadbe12e4a74a12e220cf12dd98a112a5b21f1227f09d1218d9d3120515361200790011f546a611e861ff11c9fc59119a20571194d57e1168de3811514c77114bc14c1149f222113c00b61100bba210f31c5810bfb41810ae9f6f10ae3699109959ad10987933108d2ef0108cbea210873aff107eac711056c74b104dd56b0ffd599a0fe3bfab0fe2f5fd0fe10b760fd1d4910fcc143d0fb8f4c10fb89c5c0fb172a50fa21c940f7d0cdf
  | 7, 4 => 0x1a0a201f1a0397ba19f9a9f319ed676819e4b47719d6e25419d3606619c5f3be19b45c2419988184194a9f681929eff61923b8f5191c880718f4e10a18da7e6718bc18ae18a28870189eabce185ae1601843d43e17e67a9117e0543f17c2485d17bc20f017919cb61783d36c178028051769b970176707ad172babbb170706f51702826616fac19316f8c3a616df301f16c7550716c4ecbb16a7a1ad169ad4dc1682538b167ebc1d1674e95d1656f99b163374cb161b6076160e528215f9d19d15ead3ea15e3d4b915bf0bfb15b2a53715aaf6f51585bdc915613a26155737d015554fd0154ef3781542379b15303b88152b3c7114eee25d14c25be714c1c479
  | 7, 5 => 0x1de04d2a1dd9276e1dd645d51dc7c5df1dbf2e791da432d71d9ebe2f1d5b21981d3625b71d3526381d2535041d2407091d1ff9bc1d1a31a91d157a921d134ea11d0c61251d0839f91cfddd5e1cf266f11cd264771cc80f721cb356241ca711891ca1fc5c1c9308ff1c92106b1c6ef0421c54452b1c1503291c0377111c02e4e51bf4b44a1bf318101bdb1f341bd07d241bb8628c1bb5a1481ba9074c1ba767941b9b06e31b8f4bc21b8240731b77905d1b7184981b23c71b1b1a2c101b0cee2b1b0c122d1b01564c1af0de741adb9ef91aba23451aa077081a9516701a939d131a8dde0a1a76b50e1a528cec1a28899f1a2448241a190bd81a0fd8341a0c6a94
  | 7, 6 => 0x2254b62c225227cd223fc74c22272e9b22238fc7220e8aa6220099e721ea349621da66e821da3c2021d6d25821d28361219e81df2195a69b218a64562185dc3721677a512161cccc215a0dca2125b1672118d8ca21125065210940e420fb4f1320f9197320e5768320cb0c8a20b6d82820b14afe208cb3242070a08e2059c65c202b40b220209e952016bee31ff874121fcef5c61fce16b31fcadddc1fa9b9161fa102d01f72fc451f2f304f1f25c4b81efc58d31ecad99b1ec8cee61ec8b1a91ec8714f1ebc9cbe1eb906901eb180c41ea89fbe1e9a33da1e8c7e6c1e8931f11e85d81f1e82e74f1e6e6ef41e6d8bf11e56cbc31e1b2e8b1e0c97d61e0058df
  | 7, 7 => 0x289b69732898a3ce289037b82885da4d287632fc287085772868c6752841347c282ec36b282e0aca27f773d827e4956727c003a927bc39d02787b39d2773e4862726dd4726ffdd6726ebfa1426df5c3926c8b86926c74c06269d04852671682626385dd626144d3625cd4ba525c7bf3b25c5d19325c5372925b9cf3c25b7586925a45496257d279f256ad9fc2565128125613c152549209625029ba324f1d90e24d5ba0324cde72424c4815c24bff09524bc32c924a4de90245dbecd242a74e02422aaa323e95a4623dff6a623a8da942371f15e2363757d2358f6eb23450ca4233bab092305e8be2304dae022f2275b22b12ef02289259322804cc522779e7a
  | 7, 8 => 0x2ddbe4da2db8ca292d3c059b2d189d522d15dbf32d1399f12cfd4cb22cf45da32ceec5e32cd48a3e2cc710002cc6b4a22cba5f7d2ca651be2ca409f32c9d909e2c9c3fd02c8637172c35d6762c13df762bf5fe322be357312bce9e2d2bb7e6892b93415e2b77caf02b6692a32b55b7142b5379482b3e9fc02b32a9b92b3290202b2a190d2b08aee72aff1c0f2ae3339f2ad2a9b42aca669f2ac5b9242abf74ef2a9ff2af2a9ac7da2a71ab6e2a71985b29ebfa5729e31ab929c9cb4929c9501129bfe79b29b7a5ed298caa25297cc0d4297400f8296764912961a883293af7802935e746292e66d9292d555f28e8dcd028e13c0c28e07b2128c3a7c3289b7f93
  | 7, 9 => 0x328aacd0327951d13276ea7c32681bf43217679231f3ad7631c832dd31c427d731bdaf9d31b30d7c318eb2df316e3c87315f0dca315708a131476349313507a6312ec5163107d3ae30fab30230f40e0b30f28d1230ec4ec230da716d30d3ff1530c2219f309c69a1308f3f3f308ead5a3074800e306461c7304644a53044b910302a880b301c9a442ff39f242ff0c8502ff00c9c2fd90f922fcef3112fb4080e2faa7f832fa75c792fa0d4092f9ebac62f903c322f6289282f3d7c162f27ccae2f2664432f244e602ee6a1a12ee5f83b2ee11b4d2ea15e5e2e80ed852e65c3952e46958b2e3448982e2cb24b2e1d68462e11824d2e0ba1f82dfd8d012de7e42e
  | 7, 10 => 0x3661bf253651a62f362670f835fccdd635e7bfcb35db239335c4726635ac22d8359ae37e35907712358f846f3578c84e3574f68835747c403572de9c3564cd08355ab1d0354c0f9d3545db6c353b912135389f97350e8d433509393735043b2235017f8434ea9d8534d143a234c730bd34c3851934bde41134bd92e334b3dda734aeaf2434a16be0348f27bb348ee9a3345c48993457b942343e0ef53434cfff340c055d33f8bf9833f8b6f933e9102333e033d933c1281c33be834033b8069c33b3dc6c33b2c29e33ac4949338c9ad2338929b9337098c0332b6cf0331102a833102a5c33036e713302747932d4864e32c69f3432c2068732ac8e8132a1551e
  | 7, 11 => 0x3c2cf4da3c05e1c63bfbc27a3bed95723bd23dc43bcc4b8e3bbb8b303ba453603b9777a23b6671ed3b1fa0fa3b1437703b0ed6ec3aeab5b93aa265f23aa1aa6a3a9deb413a9cdd1a3a99cd023a8e31643a8927f03a7a6f103a75749a3a5731083a5377493a46f6ad3a2919be3a1fbb5339c2e4c239bb472c39ad638a39956045395f96ae395c83673935d5823928b26a38f267cf38e99df938c12eb93899b8e13897499a387cf5323872f2083865c14c38495668382d8f773827c711381d549c3816f1a838168c59380acf4537ba5ddd37b032a837a9c13b379e351a376a4f6937655348373557a1371be0213705812c36bba0ba36936f6836817d763668da8b
  | 7, 12 => 0x4183d824417ae7e74177f9114173da3e41588a44414e70624140373440fd5c8940d54bdf40bc616840ba3bb34086c91e40811af0407b21bb4053abe3403e738d3fe79ec03fc6f07c3fbcee743fa021c53f96f1e83f7152583f5b35893f4d583b3f36e8fe3f313b653efbbcfe3ef2c9303ee60e733eadf8b13e9204e53e51fe3b3e3948983e2a98cc3e294fff3e209aba3e1439d73e098a5f3e066e433e0301fa3dccbcab3dc8296e3da22b0c3d7b3eea3d68e4823d4d45463d4337b83d35d18c3d1bf2473d1bc8603d0d3c6a3d084ce73cfa499c3ceaa2313cd54ec73cc98e253cc1d84a3cc117773cb7623b3c83af333c7eb0e93c771e663c5fea2a3c4b2c0a
  | 7, 13 => 0x462101e545eb319d45e42abb45e1f0ef45d63c9845d1eda145bd00e645b5059c459ded53459a7aba4591ff1b458c1b08457ce1024566e4914566213445661be64561370c4559b20f4541e84845361a9f451526ee4508ab2444efaef644c58ca544b0b53e44af6d2d44aae8624488eff6447f5f9c44637b7c445383ff4430796e4421a80f43f9671443e863f143cfd02243ce667f43a70ae543a5743a437f917b436627984357527d433fa33f433b59b64328f2a342fc4e1d42bfc82842b870d042a809fe429bb67042856e2f426dd934426118cd4258c7cf423f8f0e4226eed84222f01b421efd3341eec1fc41c5f7d741c3487d41be98b9418491fc41842d45
  | 7, 14 => 0x4b3060ba4b2460544afcfe734afc9a304ae809a44acc8af24ac781234aacdde34aa656694a8e4a264a7c52f94a553b434a4cd7ba4a04c69849c137dd49b6faac49b03c2b49a0cb71499f41ff4980f303497e8ab749731863495faea74955a3ff49486086492a2f2d4926880b490b118a4902b95548bcadee48ae4b26489e7dbe4869a69c485e935b485d290d4858573a4852601f483be7674816b57647ef23c547c65c0e47c2ddf347c0936847b9f59247ae2d7e478a6e5d47594c1b474faf68472f49f7472615a1470552fe4702e8f446f5e80846f506fc46f3f1d646e757da46da15bd46b17d4546b0993046a5aa934697f60b464f4da14646e00c462698db
  | 7, 15 => 0x4fcc83ec4fb750c94f87c10a4f75b00f4f47ef4c4f25ad804f09552f4f0819274ee29ddf4edf7aca4ed160d14ebdb7684eb804f24eafe4014e99d6554e8393474e8225634e5d1adb4e5aaf8b4e5a8cf94e3c11704e2ff7f04e2e2ce84df19fb44defa2b84deb64974ddfac4c4ddc293e4dd9ec3c4dae62e54da5a56a4da171e74d7c1ea04d6e1b0c4d5415874d2885244d20604a4d1a63024d194e6b4cd3f7294cb2d9fd4cae6cf64cacc4fc4ca0b7c64c9ad3b34c980e0e4c9039a14c7de44c4c74d9df4c50a0f34c2e2dab4c1021324bfbeabe4bf1bf454bd380b74bb6a0f34bafb81c4b9c124d4b9779ef4b5a26174b550f714b4480574b3f93de4b36c4a0
  | 7, 16 => 0x549ef25754920a80548e179a5477e0bf54617bf954552b8654214e0b540efd8e53f8e5f453e05ed253db3e4b539fb7ea539e2506538571565359b3fb53561912534cfb7a533d603a532862f053272c7c530dd69552e515da52d27e1452b8d9aa52b2351452afc257528cf084528577355270f6e452652dd5525ccee852504350524b30b652368d01521c231652131f6c520b52db520551e451fe031651fb152a51e1ba9751db4f1a51cea8ce51c24eaa51bb968e513f899f50fcb6f250fc017750af841c50a37433509f8ca3509cfade50945369508bf31550836d985079de065073a025506f7319505da39b5047ce895047705c50429db55013ea854fcde370
  | 7, 17 => 0x594545ac5943b16559166efa58fc5c9c58f9f4ac58d6963f58c7437a58c2ef5958bd7e3858bcfd2358b5a95e58a7d39958a0143c589f243d58612ef1583f96595813abce580aba2257f655b7578e7901578258d0574a3c0757323b6f5710d06857106ce85702d8b156fb2fd856d56a0656d3c25556cabbf056ac910056abf8c1569e151f5694a3c556713ef9565a3d7756590b9556415b8a56381351562ecd41560409b255fdc57d55f7ea8955e3586255ca845455ca7c5c55c913fe5593c9de5593c31055825803557784d6556da6c755676c7a555e780a555672e1553eb09b553165315529dc495522f610550f9dbf550d954955073dee54bb116254acc0f0
  | 7, 18 => 0x5f48864b5f13a1b05f0fe0325f0d19ab5f0b51575ebaaa545e88f3ec5e74deda5e6d15f35e4e7aea5e1f89135e0044cb5de69a595db7a25f5da496675d4631575d2de73a5d186c365d1815015d0c7e285d068fe35d017f515cd935075cc5a5c95c90af7e5c8048ac5c4850ef5c4617e25be7e2d45bd3319f5bd1ec345b96d7675b8b47325b791fcb5b7034a45b6d297d5b4c7f215b26af105b212d615b1b4a615b1760205b10def85b04eb6c5aef23a75aeb2e685aacd4df5a9fbe915a96d7c95a799ce85a7232805a3cffa55a24f22f5a1effc55a06035559f9116059d88ff459d2e09259cb15b459bf3e1359a5928559a1e079599470e7597460c8595bb8d4
  | 7, 19 => 0x649434126459fc476455bf08643c9fe56438425e6430b85d63ff7f4763d8096f63ae5c0963a5592a639d7a81639a5bfb63965c2863629167632afeaa632a33a462fec6b962ddcc1362d8cb5d62adb27b62a89ff7628562b1627d29de627b547b626faee762626a1b6245d47962415fa3622d0e096205d88361d9161e61b0ce8d61a590746184e8be61597ca760fd5a8260e5b79460dd91ac60d6c19560d3573560ce7e4960c081b7609ba710608f820d608a602b606e412060656e9f605ea91860548533603fd012603482b5602ebcf1602bde886013f4555ffed7895fecffb25fe54eea5fdec53c5fae7b465f8feac15f83829a5f6459b65f4dc09b5f4ae1ab
  | 7, 20 => 0x68ddca6368badc8d688509b66874221a686021f668377a746821124f681a14186810f89867f8c41b67e20fe067d6a2c867d461c167d44f0c67d1992867bd3c87679e3ab8679b211f679a9a75677efbbb677670876773c1ad676ae4a96767de4a6764fb6a6742a7d3673d759c6732691f672c09646722ad0067108e52670425a966e46e6666c18c7966ae513366a930f56684cbfb667cc29c6678e4496673126166606e58665c40e96658320f6653a3d9664bccff664adcf2664606fd6640f86d6603f64965dd7ad3659a579265962e4f658fd573657dcd85657bce9e6573faa46564da55655e0be1652df3b56526b9a2650c780064ef0a7e64b7656c64a6aa8e
  | 7, 21 => 0x6cd1684b6cb4bf456cb455396ca5bfe46c9bff746c66891b6c649cd26c4a4ff06c3d6c836c383a706c1cce2b6c08ef766bf616126bee9c076bbf6b7e6bb6c94b6bad69396bab9a0f6ba8875c6ba70ca76ba0ff156b9783b06b88c9956b78b4ba6b504f2a6b3804a96b3017626b21f2666afb3f026af2f3f26aefe1a56ad97ffd6ad963c86accd4e26ac987926ac4e77d6ac0491a6a7bb2e16a7438dc6a4cc3046a41b0736a3a5f1d6a0ced6c6a08220869de091c69da458569c1909169be6e3d69bc6b2669acb9506991695b69904ec9698f8f776986998d697e6e4569716f0569658b746954d60169548d246941528868ff83c268fcf56368e6746468e057d5
  | 7, 22 => 0x717d774a71541dde7152b6dd713d5d89711403f8710828917104af0870f7a15070e8ab9670db175f70d1106770cbec1270be612170a7275b7098f8c1707dcbb8707653cd704a659070397887702759d970173424700bae0e6fec830e6fd9346f6fd5c76f6fc727d96fc2e55f6fb60c1d6f9d17036f93c2616f6d0f5f6f43ea976efc04706ef35e706ef35a186ee55b736ee13b6a6edf7c9c6ecf3bf56eb17b956eac48236e991aae6e7696f56e74d7686e6656486e464c076e238d186e1b776b6e09f0ed6df1abd96dc766ec6dbdca856da035b16d8340c86d5d4dc16d567dbe6d4f0de56d2eb8f96d1b550a6d025b646d00a8586cfa59176cee2f236cdf4af9
  | 7, 23 => 0x76a6eed276903062768d3e1e768b955476883f0f766a83c47669dadc761777c4760329bf76010ff075f001ec75e78e8a75a2edc77590c5d17581b5ae7579e848755f4484755497e5753c1a05753745407506c33e74fb6bb774f8aee274e4177e74df0af474d9759b747aa90c74730a6574391d8f7419a07b7412504373ff5c9c73e5a4f873c4e75773b7125c739f2b39739d6ef273944620736b23c9734c9f76732cb951732b86d67328641772d87a3472bc21e472ba3b1172b04c0372ab5f4f72a64171728af81772800926727f3775727d876d72796bc3724243a37233e9a8722f62307216aeb77206812871fe46de71e3fb2171d3a02871cee00e71afb552
  | 7, 24 => 0x7c2395e47c1ebfe47c1e32fa7bd8a2127bd6da417bb3936c7bac5fbe7bac4d1a7b8acdea7b8055d47b7c8fb07b62a7bf7b2108ee7b103aa87acc2fde7ac3e1087aade3e47a9eb29b7a6bf5b27a5ac6337a2269da7a1a3cad79fd2fbd79fc07f679f474e879f15f8f79c9e69c79c81d307976ef16796641d9795af53879227995790cff8978f708f978ebe05e78de9bf378d0df7878ba6f2e789e7b0c7881ab0478684e627862d6897860e639785ddb12785978f078101b43780e15a17806e96477f91bf477dfd53c77dbdffd77cbd18277b2125f77af7d44776cef3577540ede77496a09773a9c7c771e7005770282c076e3667f76e3013076d0c1e376abcfae
  | 7, 25 => 0x810ac0a180f4170380d5b09b80d3e75480c5100980b1852280a4e2c78077f719806c43f7806943d1805199b4804dee4d8032d812803070bd80231ba07fca39d47f8f4a8d7f89bf0c7f8349fe7f6c93bd7f5292427f491f307f348d087f295a5c7f21f4997f1dbf9e7f1a8fd67eee8de77eeda02d7eed37017ee6282e7ec9c7b37ebec0dc7eb89a327e9e811e7e9642097e6b005c7e62c7897e37c5be7e0700227de629e77dc7732a7dc3c7c37dc1594a7db0481d7da917f67d9e80da7d97ec697d908acf7d87996f7d6e9ad67d6e825a7d6b8e997d66c07c7d291a647d22d1117cf9986b7cf70da37cb55eb97c9fbb307c9f7e7c7c85f1297c3f68397c3a5205
  | 7, 26 => 0x84b6a26a848eec4d8488c06e8478c23d845b963e84574fee844bb496842e27318428a1a9841e8ed6841e33b9841cbaf9841b456684135e9584013fe783e19bc583b99a7683b647ca83b377ea83b31a7d839a99f08394a9d48379d2b58369a809836650848363c3f68352a48683490ab08341e6cc833e3f82833dca22833c7e9483324e8f832ceba583114e2f83079e2782f798d582c9e5be82b6236a82af94f8828b485b828ac9e3826c8033824f20f6824ebd76824020ed823d0f53823c15fd8236f38f823301eb821cd3da81db8c7a81c8d79981c8c2f4819c32b2819b4b0881975c2381704eb88168cc8a816845138130b7408128f3f38119fa02810eabd9
  | 7, 27 => 0x8941ba968928487388d6051288d4431e88c3bb4f88c3770b88b6d63c88ad1ada888b0dc6888486d18869664f885bec3388522a6488505af7883ae8648838fbc38833f5518826a0348820d241881a721687f2185f87c248c387bd1ad887bb51d987a82a1f879dad88879112a487888bea878389bf8778745f8766ecea874f8de9874a584a87499d3087428a318738119c8737715887276c6e870c485c870a145787052ecb86e6c53d86cfb2ce865fd91e865f7def86519f6a86453eb9864345b3861a5c818618a37a860c2be685fefde185c3ded685b3ccb185b1d8b385ae8a6385a4cbd1859d96c68577d88585721f6a84fccbd184eb872d84d2c17584c8f402
  | 7, 28 => 0x8db72a9c8d9ebf6c8d8425078d7bbbdb8d7aed198d792ab98d4289378d3bd3218d145d498d0a84aa8cfc5fa38cefa32f8ce6acb38cdd34a38cd297818cb5433f8cac4f718c9b55918c9493468c8d4e388c8473f68c7cbb378c76a0dc8c764e5c8c6c2dc88c6c29718c491a168c1589408c120b358c0b847c8bf16b828be58ad68bdc7e198bd6858c8bd60d088ba351498ba1dbf28b9a7c8c8b82defd8b793b1c8b67488a8b3625d88b34a47b8b33bd8c8b2f2b7f8ae474e18addff2e8ac1d3288aaa1a038aa2abe88a88182a8a75f97c8a304b448a224c288a1656d289fb74e689f3be1789c21aea8998ffc98997b887898c341e895dd9a18952d794894e9e1a
  | 7, 29 => 0x934f2dc493492a3b9340ec709323bdfe92fb6e8992f9ae4292e53e3792ddd8069292804092427637923b94a0923924e792352ad99231eb739228b90e922628d291ffdd0791ecb7d991b813ea911fadd9911bcb6190eb9e8f908d554b9061903f90312b6290269eb7901bee029007e3a19007a5c38ff96af68ff3586c8ff0a8ab8fb464b68facd3798faa2cc78f94fa008f8b65ae8f70e3568f6f7fe28f69047f8f533e868f36d1908f2f8aec8f215ec08f1133548f006ca28ed6728c8ed4acb68ed0cc8d8ecc8e8d8ec7b0ec8ec451bd8eb6e2ca8ead3fb68e902fad8e5c42998e5910f58e46ca478e3d634f8e26e5f78e1ccec98e032ec18dfa8a278db99b48
  | 7, 30 => 0x97e41072979e9579977abe1e9773f442976c89139754ba519728c2da971329b996fce5c696d72ef996b479c9969c892196816d65967edfc89677bd2a964ecda796305e1095dce18f95d69c0595c7433b95c62ad995c31af8959ee858956b6c6c955a7cc09556175c95546bd09553881e95522fc3954d6df6954c1bfa954a07bc9549664b951f691794ffe11f94f0f1fb94ea215094e8795694dbd1b494c496b294c22cfc94ad781794acc9529492ddb2947cfc89947cc7b29437159c941fa722941f45fe9413414f9400e2b093d89eaf93d352ba93c669ee93c41c0193a98caf93a2254a939c8143939314a6938b73e2937ec4bf935864a69353153f9350940a
  | 7, 31 => 0x9ce2885c9cd5fbe69caed7489ca6e41b9ca6bdbc9ca0aa3d9c6395789c638aca9c31e4e49c14133a9c13384c9bea9eb89bea8a5f9bd8f2ff9bd4a9df9bab3d6d9ba5a9de9ba41e079b65def89b5bb1f19b53791e9b52b2589b2dce579b0590289b0132a19aeb76b19ae77c9a9ae20b659ad9e68b9ac04df89abae1599ab8455a9a8d7d6a9a8bf7aa9a7f96a99a79e24f9a78a26b9a5e5fd59a56ee569a31aaa69a1c8ce89a158b9b9a030f4099c9a77399c5d28899b7a33f9994f8869972845b99675f0f9937be1a99357d91991a12f1990ffb6b990e95b298f5fe4c98c6cc9598c58d0f98c30bb0989a6e7d9839f57d9811ba83980f33cf9804149497fd6b5a
  | 7, 32 => 0xa26ac316a24f97f8a2428056a241a4fda23d3a6aa23614c8a21667e8a214873fa2066a62a1f93736a1e7ef97a1d1a3aea1bcf586a1b60c82a15def42a14a8c27a13deac6a13bd84ba13530fba10bf6fba0cfbfc5a0b0d0eba0855b69a0731e1ea072054ba06ff038a06a0ba9a039bc45a02b7493a028cb9ca0230024a022680ca01eb416a01d9d3aa006866a9fa3366c9f9effc39f7bf9f09f2debc79f1dec7a9f0c24059ed42a8b9eb1c3c19e7b41be9e68ddc59e60f45a9e3bb3879e36b0469e2dbe589e0665df9dfea99e9dfb72369dfb40999debb0569deb9d439dabcbb79da9a9399d4e037f9d3f16bb9d1c0c8f9d185a189d14bd429cf729b79ce83a33
  | 7, 33 => 0xa778c454a76199bca75add60a73369e3a72b3a68a721479da71daad5a715035ca7070867a6ea9da8a6bea662a699bdbfa697cd48a6762452a672bf8ba65cb2a4a64e8b36a63f4fafa636e1dca6365dcfa6326c2ba60c73cca6070061a5f1ecc4a5ef34eaa5ef21d7a5cc6a95a5ca07faa5ae4bb6a54da927a54d45cba54213c6a53f8738a51841d6a50155e6a4f94880a4f8a110a4d35194a4a067c7a497a2f7a4626ff5a4484375a42ac53aa427599ba4234630a3f6f2dea3bd8ff3a3bb3777a3b74bbea3ac4ce7a3a86329a39fc079a375a935a333f748a32d150fa3057808a304b735a2e072faa2d8c486a2abd7d4a28a69a4a2785d63a27497a3a26fa34c
  | 7, 34 => 0xadcd0e94adbb5be8ada685f3ad74bff1ad4fc582ad444677ad433354ad1aed5fad13ee5aacf4fbe3acbf819aacb391a9ac86f3eeac8550d0ac719787ac203c81ac08d977abf9e0bdabea86aeabd61055aba7945fab7128a0ab65e7feab49c28aab377bdcab28cf69aaf7e2b6aacb7f58aaaa4cddaa71ec05aa6baa8baa687f22aa6547cdaa4544bbaa452991aa0163e3a9ce7a41a9c34916a99d6bb8a9907e58a987160ea96fccbea9536d8da940276aa930a090a927f774a8fc3611a8cd2faea89a1b07a888922ba880a6bba86f31f2a862bd1da85b9c23a84a90f6a84315e6a8255610a82101fba80feb7fa7ff01ada7df1306a7de7870a7db6d6fa7ad4c0b
  | 7, 35 => 0xb2701879b26a3914b23ccd8fb22e5d43b2069b61b20383f1b1f7fbadb1f1e989b1cb87d8b1b90588b19e29acb1918fb0b18896bbb1838f47b165fce9b165918ab14516fdb1200722b11cca9ab10ed706b0e0351cb0c810ccb09b9061b09a7092b08e7f29b08e6291b08687b5b081d339b0443e12b03b1c5fb0316723b011ba9bafedb434afec201eafe9653dafdef203afd5efccafb5dacfaf9eea97af99e6ccaf8ad50eaf7e5c2daf7c994caf6a54ceaf470c66af359018af3327ccaf2def3daf2022c0aee9412baedd696eaedbeef0aeb8f7e5aeacd1bbaea402e0ae6c4ac7ae603738ae5c93e8ae448bcfae273e52adf95653adf473f8adec1741adcd7a96
  | 7, 36 => 0xb6bfb898b6af85aab6967739b66db2f5b657f013b645a547b63e8ff7b62871f1b60ea061b5ff4747b5e0fc76b5df9bc7b5ca4c10b5b77e2ab5aa49adb59e2c06b5902909b58b1f69b581834bb57ac8adb5784485b5449823b533f09fb52bb7ccb525ac07b50f7633b4bbb986b4abb72fb49eb14fb48d6b37b46b6fb3b46a87eeb4603763b41f3c63b4122ae2b40a363cb40748eeb403b48eb3d1d119b3c24a54b3aebd22b3842a74b36c0fb2b3686ebfb35e9826b3562109b341a868b33dffa7b320141eb313de72b2f9fb01b2ea0eb9b2e61f3db2d72346b2a359d7b2a179deb2a00218b29f6498b29c2d66b28f99edb28bb2aab27d87b3b275c1e6b274a0a9
  | 7, 37 => 0xbb36bb18bb151e4fbb067030bae78f97baa52b5cba64e0c5ba506113ba47a138ba3a7919ba2fc850ba1aaad3ba11dfdbb9f6f76eb9dd9279b9cec865b9ca7d3ab9c6ad7bb9b21282b9858bbbb985498cb97a58bbb9720104b9645222b954389eb93a9098b91f90c3b9125b9ab91232bfb90d0024b8db78a7b8db3bf4b8b56134b8ad8c6db89f0619b89bc33ab8852f28b832d350b82ebfcdb81852e2b814d973b8110090b80431b8b7fafb32b7f96484b7f848dcb7da53abb7d57de9b7d3b0e4b7d2bcfab7d0812db7a8f6efb79ae05fb791368db77e2effb77957f1b7794bf6b749d50ab7491c53b7401fceb72f4b60b6fad8c9b6f1867ab6e2d1dcb6c4937a
  | 7, 38 => 0xc0c437dac0b58cbbc0ae4188c0aa5d7fc0a7fd53c0828f42c060a091c04efcebc02871dec00aaad9c006457ebfcca165bfb0bb14bf899f73bf851e63bf6dea7dbf654938bf653cc4bf52f044bf4ff589bf4ca0e7bf309476bf1f539ebf1a8222bf1361a9bf12365abefb649ebef99761beb770adbe9f0fa5be769f18be45ef81be381453be31cb13be29d51fbde508e2bde1a13ebdb59ca2bd78731bbd569d44bd3004cebd197d31bd16353ebd15572dbcfe4169bcf80b4bbcecec10bcd904bbbcc92f26bca4c4f0bc885194bc7ca571bc4e049dbc1d1430bc08914dbbfcd59abbe8a43bbbe6e79bbbbb2494bbb4f983bb9f5d81bb7be6e9bb6bf353bb5f66ff
  | 7, 39 => 0xc72a8082c722d832c71fc81ac690441dc68acfd0c677c7a3c673f56fc66f5291c66c1ee5c6315ab4c6303997c629c73fc5f87b2fc5d82793c5c2adb8c5ae292dc58dfe2bc58557c3c5825014c57c39f0c55fe387c53b428bc532c1fdc524134fc51c6308c4f3c18dc4e571b1c4cf2a05c4cca2acc4b98e87c4b85152c4828b8bc47d91c9c46975e9c406c3f6c405f0aac3c143e6c38bd864c3827a75c3753fb4c368bb42c35cbd48c35a0575c3583e79c3248b03c3101f35c2e7811ac285d157c2742114c23da4f7c23b429cc1fd94bec1f9607cc1b1df49c18fbe0fc18ac36bc17f1d37c1739970c158b17ac157bd32c1489010c124aa0ac11b76cfc0e7a473
  | 7, 40 => 0xcc67d89bcc5b0663cc4e89a5cc32a41fcc2a050dcbf05c1dcbb87a08cb9f0c58cb957383cb914436cb7d8f0bcb7d4e04cb7c3922cb78c448cb5b9707cb3a78bdcaea07e8cae24f8acad5d49ecac05273cabe2c2bcaac0d7dca9ce0aaca802be9ca7074eeca57cec8ca148944ca04774eca011952c9f8ee7ac9e8e892c9cde932c9ad816cc98e47ffc95b1a9dc93615f1c928a34fc90b667ac8f98b0cc8f8b2c0c8f6461cc8e2cba9c8da031cc8c9026fc8bad4eec89c9934c88c5676c87c4895c861da35c83a8abdc825829cc81b12f1c81824b5c8122111c808bf5dc7e4a5b2c7e4a317c7b9162ac7b58e37c7abb727c7a0b93ec75c52b8c758fffbc73fbf98
  | 7, 41 => 0xd1f4f67fd1dca0f5d1cce4d6d1c7e360d1bac628d1967357d17fd6a4d1563e9cd10eeb0ed10ba971d0f46623d0eed897d0eb3043d0bc3a17d0b92cb0d0b2fbe9d09297b6d087aa70d06fa9abd06f0e94d0649f16d062548ed00843b7cfd785f5cfb83305cfb6afd6cfa211b3cf9d6ffdcf65523ecf0b150dcef74cf6cedaf033ced1b316cea83e58ce9d354ace8368cace6b0b63ce4ad0efce2070bcce07748ecdfbffc3cdefb0f9cdef810bcdd100f8cdc8ba32cdc18071cd8357a1cd6d5593cd52d7cdcd4803e3cd43454dcd359d45cd2585cccd19e6bdcd18a10accffafb3cce6e03ecce560caccce8c07ccc52a17ccbf29a0cc86101fcc6e980bcc684041
  | 7, 42 => 0xd5e6dcbdd5d51448d5b41e40d59f3e98d58552ccd558a97bd5443201d520732bd51f7162d51e70b2d4f0f799d4eb7512d4e60e6fd4dfb9a3d4a6262ed456f126d45296d2d43a869fd430d163d42939e3d41e742ed41890d1d4138bfad40a27d4d40806fed3ff0dd7d3f580b8d3ec676dd3d3e2c2d3cbe778d3ca8f6fd3c82579d3c79162d3c51035d3bd1fd5d3b5450fd3b4ff11d39eec29d394c8cad36c2b26d35f5289d35944dbd3488b73d342f70ad33e04d2d338bdb8d32414ffd31e59f0d2f274dfd2d954e0d2d4b27bd2c7c583d2a6e32cd28c47b6d2598addd24ce525d24ac501d248728ed23b9873d23889ebd21d77dcd21a4e1cd20a21c3d2098388
  | 7, 43 => 0xda50817dda2eb777da211020d9d3059ed9c9b650d9c9159dd99d9646d98f9349d984ba31d982c8fbd95bb36bd95b6233d95402cdd9137c0cd8efac19d8ed43cdd8df48fdd8d69c0bd8d63aa6d8c624d8d8c3bfbfd8bf10e2d8b7b395d89c90c3d88dcbbed88ce72fd841a5abd8192466d80e38fad80abb2ad809fbf4d7fdd228d7fb9027d7f9dca0d7f17e9ad7e768cfd7db0a89d7c698f7d7c3a15ed7bcbfb8d7b6e0f7d7ad4458d7809995d76dd3b0d74112a8d73f0427d71f4540d71e836ad719f753d71460e3d6e7a459d6e2b88bd6e1497fd6de9e40d6d828a2d6ca8d5ed6b13ff8d6a04de8d69eb6ddd687bc3ad64732f5d64054a2d6363344d61a4d78
  | 7, 44 => 0xdfd0b776dfce52b2dfca1832dfb96348df8942cadf6ad04adf604d6adf38302cdf382235df362558df138139df130c3cdf0bc77bdee4c313deb1fadbde644b05de53bb01de4dbcd2de3e5131de165839ddea6151dddd946cddb2f137dd580b4fdd4c907edd44ebefdd29ad5edd27bf43dd2587bbdd193586dd1246badd076004dd06e3d7dcf66048dcf61870dcc2d6ebdc851221dc7a461adc797160dc56894adc52b190dc15be7adc0b8b92dc018a2adbea5838dbaaaeb5dba270bddba1d926db9ca71edb7824f2db73afb5db3dab48db39e041db35421cdb27b5cbdb24685edb032183daf3b57ddae88803dae3d806dae1e332daaf4034da61dd2cda53f26a
  | 7, 45 => 0xe52648e8e5159907e50cd6afe504fe09e4aea01ae4a9c7bfe4a63fcce4966ad9e493496fe48f5f95e45de151e44b50b2e4386609e42f31a7e414a759e405ac2be3c6fa69e398d376e37b7f5ae364a704e3247725e3106e12e30d24a9e2fe9cfee2fd77ace2f73a11e2e802f5e2d452cfe2d1c9bae2b96760e2b50a36e29557f5e28a04cae283c095e27b5cc0e278fb6ee2785dd5e277a43ce2760958e27552aee23a18e3e1f74cd8e1f35799e1f09bdde1edd638e1e4d452e1e47322e1b9431ae1560784e1469ddee13a6838e124afe5e0e4ad7be0e275e3e0d17bb7e0b0c46fe07f22d5e057fc0ce04d6edde04c5b18e03bd2b0e010dfbadffb863ddffb16f0
  | 7, 46 => 0xe9d791d3e9c3c2e1e9c148f5e9a376e3e985868ae984f115e9840b59e97494e8e96f829be964c3aee94bd022e935373ae9060583e8e297ffe8e13f4fe8cf8ba4e8c7fbc5e8a202a5e8391ceae8336057e818f2fae818e661e811424ae7eb30e7e7e5d496e7deeac6e7bd6f55e7bc1e00e7baf5ffe79d5b38e78ddb80e78c552be76c92fde74840b9e73ba6c9e72b167be71705cde7001d28e6ed781be6cd35a2e6c9bcbee6c57e21e69551c9e67125ffe669c3c7e65bb776e645392be6436dd8e6341ff9e62b425de626c786e604fcffe5f93c5de5f37bbee5f2c308e5e191b6e5b41e25e59d96b3e59a4bdce5839e4fe5728106e55176fce54ed277e529538c
  | 7, 47 => 0xeeea3911eee2b68feeca28f2eeb6c0aeeeb4623aeeaf7c3aeea663e9eea09446ee894606ee813f2cee60f2f9ee459ecdee2d6990ee12c54dee091011ee0296c1edf00c4cedecc577eddbee4dedd2f3c1edacebaced8d83bded8629efed6973f8ed36437bed26731fed25ffc0ed148f40ecf6989eecf196d9ece2a26cecc5cb2aec99ef6dec87d0bfec83f7cfec72facaec6e369fec4ae460ebd032e7ebaed3bfeba52384eb9e1840eb7e1f2aeb5bbcf8eb584f55eb4ba032eb406b8feb076764eb0226c4eafe163ceaf82623eadc87a5eacca4d1eac49d33eab44034eaac3b0beaa78c21ea90c059ea8b3a97ea659074ea5d6b67e9fa5532e9f6ac67e9e08265
  | 7, 48 => 0xf43fe823f42bd9dcf421a541f41c0488f40fe0c4f3f82decf3eb797df3dc3983f3caa704f3bb6f76f3a8a818f3a77070f396896af37209e4f367d1f7f32a4c71f31b8797f3031826f2df8832f2afb1f4f2810ca6f280ddebf27b317ef261a728f25261f5f21c2967f21bf636f21939acf1de31ecf1dccc71f1d06b38f1ce1097f1784439f170600af16ad3a3f1350785f11cb99bf1195156f101fc6ef100029ef0ffaaaef0f73096f0d31038f0c49457f0ba83bff0a48111f09b91cef08496b9f07b02c5f07522b8f04f03a7f04df3e5f041e202f02d76b9f0296f4df0029d09efae6c75ef7db586ef502352ef2e9b0fef0cfe70ef035c2bef015542eef6af60
  | 7, 49 => 0xf9042433f8dbc959f895c760f880c6d4f848f742f8456696f83c89b3f833943df82e5cddf81aa65df8037aa5f7f54a0af7f28f48f7c46fa3f7c43d1bf7acbfbbf7a84e94f79cbb55f7712f20f760f6a9f75ed51bf747f5b3f708134df6fb34a4f6fa33f4f6f4ac3ff6f4507cf6f0fbb0f6a9cb55f69beb92f68f2ba7f68924aaf67ab570f66bbaeef65e2a99f644b462f61649e1f60f6f16f60c94a5f606d993f5f16f3af5ed84a4f5e40d98f5e05daef5dbf51af5c74da0f5b4f1e4f542c7dcf53bd081f5373f08f517e2e5f50dc04cf4fa1d32f4d2a7daf4cb7685f4c930adf4a423e9f49f418ef48e01d5f48a3216f488d54ef4782ca3f46ab02bf469dc77
  | 7, 50 => 0xfd6ada13fd536d0dfd43650bfd03f230fcf71076fcef1659fcecae0dfcc3aa8ffcbd4b15fcb0afc1fcaa14ddfc7878f8fc71364efc4e747bfc457a4bfc20dd5afc02cecffbec75b6fbe92245fbe1b6edfbdae3c7fbc7748afbc60337fbbcb1d0fbb3721efbadfa39fba57992fb9c1d90fb71c623fb3e6e67fb31eed1fb2e4632fb185e60fb155584fafd96fafae284f3fad792e2facfb439fac3d065fab21684faa3a2ccfa9321d7fa56b6befa4e962dfa359d84fa2bdd19fa11d0d1f9f899fef9c5a654f9c44b15f9b7cd47f9b38880f9ab8732f98fd556f9745501f964d1c6f9611aa0f9554771f9552142f93c4d6af92dd199f9208f7cf91c22e6f90e6406
  | 7, 51 => 0xffff0634fff69ef7ffb3f673ffaa18f5ffa3c156ff86098aff640b3dff57afedff4da10aff4a5af6ff3d1588ff1f3eceff123350ff083ac1ff0402b5fef2921bfee319e4fee14d72fe971ab2fe8b7e2afe82066dfe7e7e7afe6faf54fe554becfe236c5afe0c6896fe029c7cfdf0164bfdeaed64fdd8b0defdb57673fdaefc54fd93ab53fd90ee05fd8afa16fd87d69f
  | 8, 0 => 0x144456111439cce413ec0a33133606d9131d3b5412fd05a512d88d1712c7ac7e12a036a6128177ed126f593f122bc8a911f546a6117fcfcb116093e11101c9f510bcd6ce109989db108a8de8106602d20f52f7e70f1faec60eccb7400eb2ba8a0e62c7b30db6ae630db3a33c0d359d660d31a8270d2e3d660d2c2e290cf6d6570cda57470cd29d6b0cc838990b8bbf6b0b203b970b15b6280ae68dfb0ae213d90a5133e109c8d28f0970372308cb2a3507f0d02407a3890607852a5a075d3abb07540f0806940e550626d89105a02dba04e56c620499b2c10451cc9a0426a5410402104d03e5727602f5fddb020fff7e019bcd0d01737d88011dc737002f4827
  | 8, 1 => 0x248349f2242a74e0241a19e723fc0e4423d4986c23937e852358f6eb2238b79e2232fccd220a9a9b2209c1492205790021da3c2021a9023c212bd53220bd10b4204508b51feab86f1fbe639e1f96edc61f505e561f28e87e1eaec2be1dbf2e791da0f8bb1d43fbd41d22f2e51cc1ea541c3bd1d81c02e4e51b9b06e31ad3e37a1a6beff41a52295d1a51558f1a4426601a3039c419edd2a919959b0d1983ef5b19728323196926bf195708111917953718ed5c0818bc18ae18b98c20189246be1867ad141803566017c0281517a485a01742223f1741648716c885cc169f5cd9167ebc1d167506e1161ad833155b070714f312d414c25be714755aa7147387c8
  | 8, 2 => 0x3d9cd9ed3d88f5423d7b1e3a3d0bb5b13ce83b323ce7d84a3c5cd0913ba453603b9517d93b8c25f93b8834553a4a87f93a1aa6c2392a12193889bf72387f886f3860df7e380b1a5e37fc88ca37a8b67b375c328c3661bf2536209e1535db2393358f846f3578c84e35736564352b3a5934d1c21a33e83ed83354954533513a60327c9e7a31b30d7c313507a630b17a1b30a9414830a6803d307f0a653069bd2d2ff1212a2f21b87a2ee5f83b2dbb214e2d7c3bfb2d6782ad2cf45da32c33b3742b5379482aa9504829e93d172990644b2900b4f728f2496d27a4a97827928aca27819342276f815f25e008592547379b25029ba3250036df249d63ef24923197
  | 8, 3 => 0x4f85907a4f4e6d214f1c75a54f01e97c4ed13bb34e31041e4dcff4e94cfebf194c50a0f34be20cd84b550f714b36c4a04b0d46544a93910d4a258bc54a0c99e049e5240849dfd61949c137dd490e14d748be36e9482cc71147e5621747aec13b479295b94749554c470ecdb246d95771458b6160455fb1d04541e848452bb7f644efaef6448b58424488eff644333198436b49e542ed440f42a809fe41cd32dd41a234a6417604ab412582f0411da5b740fd5c8940f62fdf409f8ab4409e34a4408d4406400015073ff1a89f3fd242ec3fc0243e3f643da43f521ef63f1911403eb72f933e51fe3b3e22f7d83e0da1cd3e0800243da3a9703da141243d9f9c85
  | 8, 4 => 0x63716914630363cc62a89ff7621b7fc561fe340661b0ce8d619f6a45603fd01260364b426013f4556001d5a75e6214035e4f53365e4e7aea5e471a635db7a25f5d017f515c6c86d75c5597f65bcd8fcd5b8a9b545b7badac5ab5abb15a9a33625a910ab55a24f22f59bf3e13595bb8d458652e3d572b3dcc56cff38d56cdce4e56a65876567ab1f456713ef9564fc878563d6c9d562852a05619d07f55fdc57d552f3dc75516b86d5514da2a5400b90d53fc1e2653e9ff7853d9433553ad13b6533d435d5325690852d41b9452c6dafb526f455b52377d0751a2f1b55164663951529dc45123e0195111b38450c1bb7d506e3a1a505960925046c4424fed6a86
  | 8, 5 => 0x75910ad37584e27374e1c74f749a204b748bed82745985b3742c1b0373f742fa73be14ec73ba132f7391a15173793d24733d135672f58c2c712a2db9700149d46fef2b266f9675c96f1f7e7a6ee55b736e3ca8b56e04382c6d97aec66d42739e6d16df326ce0bd3b6cd46e566c96dad26bf88c416bf5ec266bf2d3266be3cd786bd02c766bbf6b7e6b58cb236af4746f6aeac5db6a866f276a75398c6a7438dc6a314b076a20792e6a0e5a806999900369904ec96986998d69415288690b8184690b0d396874221a685bd80f67af13ba6722ad0067108e52664b1a33664a2e4d6608c413655e0be1655be55d64d6e24c644d15206430b85d63e020e463ce0236
  | 8, 6 => 0x8ca877188c9dbddd8c5ba5cf8b659dc48b3625d88b1d15ca8911bc2488f2ca4188c3fb8588a3b6dc881c49d687abe57287a8462486bb2776868acfaf8646d6de861b4d85861a5c8185a3bc0f857f377784d0ab2d84135e958402ce3784013fe783974926838f9fac836cb1a68302b3d68260f229824ebd7681f4635f81a2fbbd816c4ed88124f5e7811ec7de80b1852280067e947fbb0c1d7f2d59fd7f1e4fa97ed5e67c7e67abc27dc3c7c37d57e2b57c40e7c27c1b05047b9abeb87b7c8fb07b4367897af98ef17ab727867a7938dc79ff8fe979fc07f67937382477cbd182773a3b4c76abcfae7673e45e764d3db5764401fc76374ac775a337077596bf2d
  | 8, 7 => 0x9a80d3c49a7af97c9a79e24f9a02cdee99f9d8c399d4553f999e3acc99661cd8991cda3d98e639c898c8770b98a7fe43989ed4679839f57d97de4ccf97b3be839790a9e097181da996f519d9967edfc8966e67f096608734964fc4fc960bbbd995cb9afe95b97c5095a70165956af0e49542aab194ffe11f94dbd1b49492ddb29452b81d9437159c94213f909406f9df93a06ffc93080b4c92bd460992a93537928a05769244de839242763791ffdd0791505196913e368f911bcb6190c13cd39094369190761323903af60b902d5b0c8ff96af68f9730f68f8b65ae8f0950aa8f0252678ef8c9ee8e5c135a8e349d828dbf9f568d8425078d4f66ca8cb80d3c
  | 8, 8 => 0xb0b62913b0316723aff87daeaf8e44b8af359018af1d0a4eaf0a244eae9fb3e9adf473f8ad70b361acd99b96ac584a90aba7945fab8e1314ab858806ab75d046ab7128a0aa70fe3da96bd003a92e1f67a91c00b9a906a98fa8fdcabba8f48ae1a837e8f9a7787976a7697e48a7420870a70cc526a6ea9da8a648124ca643b4c5a5ef21d7a5dd0329a57263d1a4c9dd97a4c92733a4234630a3bebdf8a3bd12ada2729855a26835d3a1ea2ffda0e18795a0bdc985a022680c9f9b20929ee8568d9deb9d439de491ff9ddb52d89d717a869cee05e09c6b500d9c26fc249c08a19f9bed4a379bea8a5f9bca85189b87d20b9b4c7f429b237b579b0e75849a8d182a
  | 8, 9 => 0xc6dc9e7ac68acfd0c6579413c6457565c629c73fc613a061c5af49adc5164b1ec492f2f4c43bc065c3827a75c33bcbb0c242cba7c169a7a0c1645d2cc11b76cfc0edcc81c0a94172c09467eac088584ac02126d4bfd6d0e9bfa320febf942fc8bebd2cbbbd95ab3dbd541193bcc844cbbc41653bbc1d1430bb32f41dbaa031c9ba7a062eba47a138ba322c81ba2b822dba11faf3b9fc0058b9c192a0b9a45e1db981579cb9653685b93140c9b8db3bf4b8b93da7b800f691b7ba7b55b7acf0edb7aa7e56b6e02c80b5f481dbb5bdd37bb536f93db41a71fab40748eeb3ef6d88b35ff266b275c1e6b25ec8e9b1f1f8aeb19f34c8b1838f47b158ad0fb14a7c74
  | 8, 10 => 0xdb2c04c2dae1e332dabcacbbdab6ff36da5e734eda067d68d9f67adfd9e2caf7d99ad6ebd963f390d80e38fad7fdd228d7c1c93cd753c3f4d749a837d71460e3d7000549d6a4388cd69e5019d676da41d58f793dd544585fd5053b33d4c65289d4b4a79ed48d31c6d45050ead428db12d4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d277431ed271ba71d23eabb7d20f18d0d118e234d111535ad0bc3a17d0ab1f49cf7791e2cf54f589cee4c42bceca0d03ceb7c1d8cddc3d11cdc8ba32cd79adfbcccd458fcca5cfb7ca965058ca93785dca8c625dc9ad816cc9123a57c90dcec6c8bac5fac82a4e78c7fd48dcc7b80108c74aa3c2c708d5a6
  | 8, 11 => 0xed03ec8becf3ebfdece124ddeccf062fecc677f9ec85e6b5ec663512ec58a0dbec01c0ebebf3dd49ebeba476ebe13684eb8687baeb7d2b56eb6b0ca8eb5881baeb1c83beeacf38b1eac36ef1eab44034eaac3b0beaa4dc92ea5d0618ea36d74ae9f6ba3be9e3dfc4e9b88a37e8f3ed30e78c552be76e1fb8e7311744e7125d9fe6c3db03e6a45857e6918e0be6527f1ce5f93c5de5f2c308e5856fa9e5685c65e5563db7e50d18f3e4ee680be4386609e3cc9162e3a3bb46e3412cc1e286305de1f09bdde1c02f6ee183f5d5e0b0bd65e042b81de03fa7b4df1b03fddeae0fc1de7c5035de139a83ddf5fcc6ddce86eedc5b1b28dc06615adb7c6105db747efc
  | 8, 12 => 0xff652815ff33d146ff257e59ff123350fee73185fee14d72feceb7ccfebb539efe971ab2fe96364ffdb187fafd76da79fd1304b1fcf71076fcd4c3e5fbcfa734fbadfa39fba0a51cfb3c38d9fb1f7172f9554771f8efc2edf8ec2452f8437cc5f8350b36f8037aa5f7af6be0f779aaaaf75ba0adf63e7977f61649e1f4c886ecf4b6683ef46969daf3c7c4c5f36e4cfcf303e5cdf29bf981f26d989ff24622c7f2084b3af1de1c4af198da04f179c596f0715766f071128bf05ab396f029aa86eecba126eeca28f2eeb98278ee9b0dd6ee9a4055ee18b783ee12c54dedacebaceda087bded71f1d3ed070007
  | 9, 0 => 0xfe971ab2c708d5a6c68acfd0c43bc065c0a94172b158ad0fa0e187959437159c8302b3d64e31041e46d95771448b5842196926bf1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2026090200000000024008082440000504482000018a07101001442048080007014400003040e204000040910212140214c00008600c4058440441304001a0091000010d048808008601c40408510813000021a0110000000100404008680c40400000000080021a0510061101028c10000000000c0043402202001a0031000000000000c00000000000000040107c010a421800010d028808000000000a0000000007
  | 1 => 0x200002048808000001420600028122000002003100000c50188000000000004004040e2000018201102000c51008100000000018000000610300000070830004002881000a010a400003140a200002824210100109018800000301440800000000010019009101001080388000062988404000000000b002804690000085210800002001c40800104122040000c091010008521080800a21024000050484200
  | 2 => 0x21a0710100002028808000001420c000080e20200004051020010942080000050244040053109202001920910000041100810000018020c000000e103000000108180148434808004288040800304c0204002828210000000048418004281c40000500c5204002808690100002038800002a004408000000610600180609020000004840c006080c40800415042000010207100000410288100064990400000080e204
  | 3 => 0x10a01102000004344000020024408004240e202001200710000000028408006488040800058402040001c0910000000028400004281c40800304122040021209100001010288000062814404000180e2020028082900001090288000048920400000180a2000028262101000c11008100082880408000080620200000000050000a048810008080c40800414022000010209101000c901880000030244080052051200
  | 4 => 0xc071020001201880000288a0400004040a2040001c09102000c504880800a08a0400004140e2020021a031000014031480800a221240400324062020000c091000000010041000648144000021402200002888690000148414800004080c4040030406200000002008300141120808006481c4040003812202002120310100081020808008688040800214122040010207101000c104880000a020a408003040a204
  | 5 => 0x20207101000810088080062988408005210d2000010a031020000a018800004a08240000000021060020a051010000001040400a019240800100062040020a01101000c90088080040814404003040a200000280710200141430808002081c408004240220020a8880982001402148080040804400000280e20400004051000000a01880800a021240400404022000002007100001444048100082a08404004240e200
  | 6 => 0x292861010010102880800a210240600414122000018a0110100000214418008a880408000280e20200192071000000e0188000064990404003040620200028031000000a038800000301c40000000811030018207101000c900880000a010a40800204062000028a86101000c0028810000100c4080020412200002802490100101018808000102440000324122020018009102000c500880000a221a4040005406204
  | 7 => 0x182091010014043480000a620a40000304022020018a03101000080388000084804404000500620200024051000000002440c006080440000414062000020a051000005403881000030144040050508202000000208480008048808004282440000310122020000020081801010088080084a1040400434122000028264100000001004240060814404005004920000280289000014c14480000a4082400002040a200
  | 8 => 0x1a8031020010501880800a211a400004340e200000900710000085018800004800c400002040820000082031020009401880800428904000031412200000a007100000002044180020082408004140e200001aa0310200150234800006481440400510c12020010a0510000002018800006400c40400104022040021a8610100109028808008080c4000040441204001800310100016404810000020220c000010d102
  | 9 => 0x428820000003840800001922040000085100000006208100000314408008480c40800000021020000060082000c504881000001022000000105100000000308200000424400000021220800000841040000064882000004044100000190200000001210400000030810000032040800000822040000081102000000708200000028410000000c20000000121004228042980000c00488080024890400004040e204
  | 10 => 0x8288100084038808002081c4040000085102001080910000055028808000001c200000010810000000248810000030440800002122040000091100000006288200000304410008a81440000000c5100000008688200108008800000019220000000411040000001080000c5028810000010820000000c410400000010820000021040800000102000000104104000000908100000120400000020a2080000041100
  | 11 => 0x18003102000850288080086804408000000810200192011020010d038810000a814404004100e200001920710200000410400006401440400150122000010805101000410288080082804408002100a200001aa0510000054028808008a014400004140e2040010a03101000d40288080000202200002140e2020000060880000d400881000820144000010406202000a8051000000042040800002022040000081104
  | 12 => 0x2024090200081038810000021820400000901000018801102000001444000084014400000004810200128091000010d028810008200440000450062000002a05100001080188000064824408003540a202000002808000105028810000a00c408002500e2020021a0310200085048808002a81440000324062040012803100001150188100062014404002100e2000020a031020010100881000420244040010412202
  | 13 => 0x820710000000134400006280c40800204122040021201102000c4028810000011a200004240e2040018809102000d40188080000092200001040a2000022a05101000c4008808000020820400204062040018a0110200095018810002a01c404003140e204001880310200085008808002080c40000104122000010201102000c800880800420044040021002200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x800041208840020f048381a010280010030602c1401048041007030140204018080200
  | 5, 1 => 0x8160a8042813
  | 6, 0 => 0x1486850010489c4c2612890182311084401f0f018020c0e8180a1c0d86802190c0042e01
  | 6, 1 => 0xd078583c048ec183a048e470371b0d46801198c86230178b85a05000b05601048345405
  | 6, 2 => 0x1a93472012605c96281000472392512490471a9180245220206643210fc82401f8d47c3d
  | 6, 3 => 0x61700a5b14004b4590c1600c391c95c72562a9500033298b0025207078a2092813c504e
  | 6, 4 => 0x32830020c030e4c833318e4c401308c8023f300247209008000a5f2d0e4784a2f014ba00
  | 6, 5 => 0x3a9446674061cca43f189c8e2051f914e06f1f9b8da0d361ac3c020f018d4693419cb266
  | 6, 6 => 0x1fa00fe7e1c814fa7c008b8727b309e8181a3c804f0053b93c0a09049900c05021d81248
  | 6, 7 => 0x8c84a0f452241288438b4021a1f218420100894020103215080518a0d043d030010201
  | 6, 8 => 0x4ba58bc5a440012a9449914029248805200628048448f00a38b41e0f2351801458e47c5c
  | 6, 9 => 0x11a78023f2590072094e8a1383c4d9f4a06f4d19ccc023a0040a5a008788c1e1fa653056
  | 6, 10 => 0x1419d5205540c800095387c2ea652a90c2a3402884a062a0fca2a1000f4e0a00f0013e96
  | 6, 11 => 0x62a95a26030a4025b240e4580c16814ce3528824cc314b229262c1f801586f5580154a2
  | 6, 12 => 0x188140a0b1fa400a3c0319c50b43e000acb3178e564b1581d002225782400ae199a0802f
  | 6, 13 => 0x5c0783cb70081400590099c4cb62d22d1687492396a050014c1080198cc18011c8000200
  | 6, 14 => 0xf0147e005e02400675d800bcba228181c670183c0c4048ae50284360d09c67491dca223
  | 6, 15 => 0x2f27c0267608f4c60135a5980831cafc36be2b814fa5d0081400bd500007239198049c29
  | 6, 16 => 0x63878720c46b19583904824c4760f0040805000fc027d0f31402c461974fa060d0018439
  | 6, 17 => 0x48799a3714330ce0006079548865ac464404423994091919cce552d02490b964a88d6c8
  | 6, 18 => 0x69889a466688bc0a0d04b41360c1f9f4303f0309850214f88d266a3080408cf0085d9c5a
  | 6, 19 => 0x6b8c83c171e8045808008a06a1e061c050c116b487c9b163580c01233544a5b33b507ea8
  | 6, 20 => 0x58a59bc516e9c0e29106138a8174b004aadc008ddb65b29831b4d956018aa3435000eed8
  | 6, 21 => 0x2a8309c001c878085d240e5449f02030ce052237c0a05049597a01288e40cd104920f400
  | 6, 22 => 0x23399caa81cb39c8d200870045d1c879c6005fb8872011e06954c945b8434334db71c06e
  | 6, 23 => 0x33a206c281c820c20104ba516390f3189c061c91498e60036012097400144003622088e7
  | 6, 24 => 0x2e958000133959b0f1008300e6178151de01272d1dc6716bb4720162bb1aaeb1b2f1d473
  | 6, 25 => 0xbd5e8f1140a002f004814ba48560684a1e798049c0929369aa682888446bd1c9c13ef2
  | 6, 26 => 0x305fafc10911f6fa0601818f92d079f0017b97570961f94800a83e8f450012d101ec06
  | 6, 27 => 0x400b24d9bd4448140783a6c618a03d00128043e5b1327c0cff510819ef37f0e4026f
  | 6, 28 => 0x6a8b13067448e56b041cbc0fb03641985cad1c815bc8b028043c001416604968083c8c09
  | 6, 29 => 0xb3000510f420585300970a8a2062cc180b76998ce0100960585983b28de0c1ec1a0a0c
  | 6, 30 => 0x4878d10e200240a350001800aa850300a31868d6190b5397e14328483050672c8c5b000
  | 6, 31 => 0x5a824de01850049f1200a6c50d800375d0c000140621e1f85623101fb1472050627e1e01
  | 6, 32 => 0x14c5812017c8e4a315031699ab872878426e064503ca81044de2e802a5d061e048045a05
  | 6, 33 => 0x1f9a9c01e8b804a60978860be1e17824024833818de510f024e68804a340ad9030047272
  | 6, 34 => 0x1412a342f0d00570954f82400678586800d5008323205000f63028049494e395ba4c7233
  | 6, 35 => 0x8e120002864970126747001923d00830185a3ac014405028f4040c030040c003e95c731b
  | 6, 36 => 0x49b42463f9102c01210083240e16db38fe3f5281402288f8fc649b314783cbc8eae03c09
  | 6, 37 => 0x667d000040261
  | 7, 0 => 0x234b8952d1ccb25700061ea540994922507a03018640593c9e4801008fe4d251c878bd24
  | 7, 1 => 0x244d26a2900cd00d2599c926239161e8720504cb0900999402625b980065f26048047221
  | 7, 2 => 0x9f4f679299219e4a2f031643c066497a56059dce8bc01974e67138938d26e3f1fcd8023f
  | 7, 3 => 0x9f87a00061f824120900814133e00cc812015e98404051f88a4e5c352a24a094fccc7276
  | 7, 4 => 0x51a4d453b4d0ed2ca2078020c02d0e843f1f814e21e1f12282541401a8048960064a05
  | 7, 5 => 0x9ed1e653e649e86b4c99800000592a3812099f0e6814b00d2a7d491622c0009a40e40d47
  | 7, 6 => 0x998787a1ea80169e0c97cce503f0f0b4023902b48cf4ea5cc86b4d0302674674d8180c39
  | 7, 7 => 0x9d01a7d52004ae984451014ed3c04d480c3f960040a7a942481848a95480205a893e8e92
  | 7, 8 => 0x1800400060b9380a3f234907239179200a5604cad4e00048f69754a9ce00c3f9f9fa5653
  | 7, 9 => 0x3bb14a23e04d36ac925880170014e22296924901891279dd56694654494ec062f1009d41
  | 7, 10 => 0x3d0a012b80300402399649869430d521b5582b13a863d008269a0114c9c1333ab8145333
  | 7, 11 => 0x800886b3e035685822490e65421241985009a9cfc0b0002d42b3389f0be4c01a58be487a
  | 7, 12 => 0x1187ca60c1f01a79263f0e4ba052716c0a392e8fc307a6c0fc0c002a03001349650c721e
  | 7, 13 => 0x1e8240d5d0f01ab801aa8267c0000d20d84d922a00c0968c2ab6061fcbc580593cb40200
  | 7, 14 => 0x48068667b01d80b33998d072673b268683faf94e5409941e8122c93d78ba3f4c0247e6b
  | 7, 15 => 0x20002c4059296c132c924c92439a38e40b2f009747300029da5f61944e00c37939747ef1
  | 7, 16 => 0x30027033004c402c51cd2686660e9fa57538f4d01292acccc0155b2026be090087ac609
  | 7, 17 => 0x644000d55030264e091cd1c7356270795b24030e61333944a47f3e280d412093d5943c76
  | 7, 18 => 0x4d3c9d621fcfe5d66028046924338024a069bcd45133032f4c80003024002804c12a049
  | 7, 19 => 0xb3ae09c0100c90d73d031e80d249f0180c7a1349e0b325ecb83c00ac5641f270f0e40b26
  | 7, 20 => 0x8180d2c1427c0033a38180235a08e41261974224a634b150445c14096ac7a958197e06
  | 7, 21 => 0xa30c43d69a450c0c06008147e06b400400399bcb9262ca1d700b4d29b301343629764846
  | 7, 22 => 0xaca480239140fc020102c947a671fb48d6396d51c193a6d1ac0d470f026485799d1c7f32
  | 7, 23 => 0x2350e7800854945a3f1fb2682a8600007e391cc025761a81740c768007800681cb1a5605
  | 7, 24 => 0x4c96db673134ad8a79c0180a01140e47eb82cc903c76a3d4c1256034f8a96b02cf0036a
  | 7, 25 => 0x9dc9ac40c9c0f678050083270065c4eeb8096d01a9e7a93a4add26a5818bb34a7cb0ce3f
  | 7, 26 => 0x9f0e4012b001a07e7c6881658062b00412453d078001eb78cc7ebd2da4ac2001c8f41209
  | 7, 27 => 0x285643c3f3d078e127308899e9f001d8ea391687a4805b8dc2933d9987a64099ed7e8854
  | 7, 28 => 0xf5d00292028780a01028187e05925847e093d01ae605008bc3c0919c996f47ac8040372
  | 7, 29 => 0x958247f3e93026d28910a1c721e04ccaec28035dc7e49048265e0600ddaea059e2485805
  | 7, 30 => 0xa40fc0c0604de00d4804cf686d464878007a3fc94ed429c54c133fa90cc12460324d2409
  | 7, 31 => 0x29e8020604824581e24024b45c04de64e359bcaa99253d26e5209931ca51451f8fdb42d
  | 7, 32 => 0x230f088069581924061a38073434a1ea6727bdc5ec076030fec006bd5580201338fde439
  | 7, 33 => 0x4901666399f014413d048243c673b0164b5504ce00c05a38047e299799c0c53049d80b7c
  | 7, 34 => 0x3d0787e7699cd40b4795490003f92c9ebe66028264e76131e80017490186a01384cd243f
  | 7, 35 => 0x364c6a6051fc9254a7339d87e092001473320051c0355bed407f272f2d0733d338fe50de
  | 7, 36 => 0x9503256709c11a58769fa492270048000b20048e40a099a8181209a90180a1e1accefd58
  | 7, 37 => 0x6a8b472090287a5800005da8e099d4ae7d7f030fc1293a48168e063a1646b58a20243c46
  | 7, 38 => 0xc10269e3304e064a00049e89000974b8120c02c907f3e1fc9f007a9292a863f00a6ebe01
  | 7, 39 => 0x4001800091a0189001009da585499d543c541587a86d892cfa7c091f8018b671a60c0348
  | 7, 40 => 0xc214ebe00144cc0c17030249124a392278051c8a00d3d9a004ce92a9cac0a060f52e7c01
  | 7, 41 => 0x9213866091f804f4920081402700f4fc1201048fe7506b05a570a804d66563904d1e4ab8
  | 7, 42 => 0xf026b93e0f0901209338e40c09c2815212e78825ca3fa1c9c0c005d8e614761e8007342
  | 7, 43 => 0x30307e01a98064e093b0040c001c814133839c9ea43f9319d2434ab5f27006a7e180248
  | 7, 44 => 0x3d025252b104b00c1e86b54b622960241201ac8e4ce09c45d92555000bc0d58358f4a187
  | 7, 45 => 0x49c127e1ce2704001f1f402012e8329839a19d8ac26960264a00008e00c4f200240c6c
  | 7, 46 => 0x3382486330f0000b8a030243d26170e472010451ab8420349ec039308fc12d8a3cac034b
  | 7, 47 => 0x1fb028d32028264d370007a983900a7ed359048047f6104ccdaadb04d7dab8b3b000ef69
  | 7, 48 => 0x78824cc329d522481e1cd1cf4d88b0165e1e92b600239a90180d3eac879863fa34980d47
  | 7, 49 => 0x30fe4e39a18fdb253060064e0568ccc7e3f0492b183f1ca48793e1a832667e99cac7209
  | 7, 50 => 0x264e6595cac72063f1d80c1e9e0047f370651a58001c8fc3c015c566c35564a228f27
  | 7, 51 => 0x382e47200000fc73342429cec065c1389c06028e40af10287a4809650f67af1b39500c01
  | 7, 52 => 0xd1c0b27984c57035200243d273d00179349249e01461c9eb1b4b9981a5239000f5852e
  | 7, 53 => 0x9987a7e3f00a480a7a035f0720104ccced8e04bb050009708c02ff009847347034010933
  | 7, 54 => 0x924f40d3e5c50283449a0152401966414f25934ea700993d72961e0281a712693e3e6609
  | 7, 55 => 0xa38fc0d43049ae5639b4b107a490352413492e9764f3e98d628c091e01a580c1ce460239
  | 7, 56 => 0x4a21e30f850ce9b6716c9e8e33a0d8a4801800066e4f00cf28f5f04abcce2c1fd1db192
  | 7, 57 => 0x9600249129c032653bae5d80155049da8e5d04824020124000120929b5401461ad1c7369
  | 7, 58 => 0x31b812391fd480c9b1f99e8e3f1c8f43d3302cd6687a360d67c0992cae494b278f47e33
  | 7, 59 => 0x960264f26499e847490f0240b4399e4c03590349510d1954fc00f1a6cb9554f9d560ed60
  | 7, 60 => 0x30e40a01a9cb24f49008047325048787f520354c6a1e030040d24963240201032487f2b
  | 7, 61 => 0x8041239540267a1e19c98133399d1c2f96938781327ab02656061ae56ab33ca0fe4b4b
  | 7, 62 => 0xcc2980933912a4924924858090319ed2051f8187282000d08c23060f657376949d253e
  | 7, 63 => 0x1cd1c00061fd4e90201fc941327a39dc0c0993014007a3d49aa57692030fc01048828b25
  | 7, 64 => 0xccc0d590f27c3d4795c9ab25ba68e666059250d24d81cd0e583f134928e9f9f4b07f3e
  | 7, 65 => 0x8f8fc7246940183c010007872050494073979d49cf40103018b2214e015b93304a300039
  | 7, 66 => 0x33498ac061f800720619e61935f1ccac029249c900a33031d87e069f024000129ba01809
  | 7, 67 => 0x7a51c0a3eb0cb0039a99c900c05000007e4e99e65447699d487325a1c9ac00911cd40067
  | 7, 68 => 0x9f078a99d95ccc0c064b8e46692ce4fa660104d725d9b9281a8e06999287206978248d56
  | 7, 69 => 0x1fa4c0217a1910023faae78bd3e2d00665333801418533b4aca6763d0164e051e8fc7e09
  | 7, 70 => 0x9c0f002542ccfa5a480652c7e0100ccc9092d0004ed4fac8fcf4062ee7ed2001a0266240
  | 7, 71 => 0x8cced2ea3cce76d51c9203c01501d80d5800c93436797acc0c2c9d07813509fc924e09
  | 7, 72 => 0x1c824503f1ce8c132b800e674610287a7da21e87872090f06a7c099619e687a04c964a01
  | 7, 73 => 0x75806b00600d2c6735048f49039d21666e003802412352dd6287430d4b802390f4fc02d0
  | 7, 74 => 0x99c0a0504c966601ab4000b3d279fa8e88008a0ec1e1f8043d3c92d406926360e47f2b
  | 7, 75 => 0x12d340a051cc9e563f1accc180627506713399cac90053381a9a9b1c806c209a9006663f
  | 7, 76 => 0x1c99ccf3e1ed2c3c40cc2c00a09a0c9d25a5a859c0a01628167e7a1fc9e4f52a18d45a39
  | 7, 77 => 0x98ce03d271e024135c994b264480282696280f0a26737afca0fc091f8b2783f035827d26
  | 7, 78 => 0x4bce8e009a69a6f341442a4d4d99814123900826532c9324a8e769451c66a89dc96667a
  | 7, 79 => 0x2cc0256059802c0201a90303c099649e7930004ae643fd3cce961e674ac0a001c9e80c46
  | 7, 80 => 0x939e8004014139b0001fc9a9f3e02878032c24024722a0f565240100d1ce076a6ea17b2e
  | 7, 81 => 0xa18000c099394835261f93800340f4e87e051e8b0347e4f8f00a011406812019351c0292
  | 7, 82 => 0x33ccabf00d58fc1201930fe98009f549a406244ee573eaceaa9876a3d4cfc5c061535348
  | 7, 83 => 0x141e99277363e40b002e9db587a3b51eb27aa480170011fae1e246000780a1e008fe663d
  | 7, 84 => 0x48fe647a33cb0ba09a18fe400102d1c72482d4ea6b5f00806a4091c8041338028183dad
  | 7, 85 => 0x9650e4e0900014cd013b12170090300402011c9d87a0504d64fc39961eb5d263449c123f
  | 7, 86 => 0x140303c392a01ab067028247f3d3d26e5439a3818ec3f1f8fe4828946be58503381a4e06
  | 7, 87 => 0x30783c56d802400f1acc983d0a19ce08033b3b468d335907872019924a54051f81a9a39
  | 7, 88 => 0x3b0fc7f471cd5413401f9724d331fbb64c00a34b00293804483c39491841806938269639
  | 7, 89 => 0x2d600c3400d1e6b56d9ad259b2a08a00d330285c7fb193534692b9751c660094cf80a05
  | 7, 90 => 0x951de623f9c078f45c2717019470f078f5b4648fd8033a00187e09938254e091f8e6841e
  | 7, 91 => 0xa4006813395ccdb09b0f17e9352a3d498a3900c90121e340040039048b52400444680040
  | 7, 92 => 0x3f0e76d25930e6961b0f4c8f4019400621589f0013f981f8240a481f804121e1cc9a51b5
  | 7, 93 => 0x99805243903168d0093d0247e5334006992cdb8fc023f0001a54090f52e9e503b4a28f24
  | 7, 94 => 0x541dc027a00ce84d330b83401b9ac55a4e56028843c28dc0e4733b928168609a357db423
  | 7, 95 => 0x998cc729200830023f1a02403381c8148c2c0299df63f99d0c0c0600dd8de1e272480c54
  | 7, 96 => 0xa3824727a93d0c122c04d4e4c5e9219cec1ea1c94ec00270266606ae5a40b2b9f8780c4e
  | 7, 97 => 0xf4a66f24339f8023f04d84b62968c9c46091cc503d410094d7a011e4f4660c004ac3d53
  | 7, 98 => 0x488012001c8fca809049a0729fb0349067aab51c73762e8b2785a1a0ce7f3fa80040a05
  | 7, 99 => 0x4ce0021e00176581e1e14e7d3ea10f4501e03016c13e0299665592ed2e4839032e25639
  | 7, 100 => 0x33400a7a3b4b00d3e1ec940a0099d80743900ab03d330000605ba365d9703d9e0cc0c7d
  | 7, 101 => 0x492255251fb24908d935847a01034e80abda38a018392a9e801431c8277605951866a17
  | 7, 102 => 0x1fa7e7c011c8a0d93d958265605034ce881e9622256060f07802011a0243d333b5012601
  | 7, 103 => 0x4d8000b0b
  | 8, 0 => 0x975340a761cd7e4e3f1f8fc6a3f9e8fe592e9f01412059549473601cc007f291cda47209
  | 8, 1 => 0x958307f00028240b37a651e4a05a38e6523995d047e3f028fc7f31958e67d3e0481a6b3f
  | 8, 2 => 0xf024ed2b1fd4a0039048fc0b00b3826583f0f4ce523994cf69e3f030180d601fcacec06
  | 8, 3 => 0xb38fc7337a65480d4902d1c0d5004ccc73261fa480c010080402069e8167a009a1ea9753
  | 8, 4 => 0x1c9e8f4391cdda780593cd26755a856413293d0fe6692028fe7f4d00824723902d627935
  | 8, 5 => 0x1fcbc7f55008187e3f028147e05009f80a05048265c000302403431f8187e391f8185039
  | 8, 6 => 0x48fc1205aad54f439970fe4f3b02d700b411c81a4b48ac0fe6a3f008fc132a04d1c1328
  | 8, 7 => 0x1fd007e3f1f8fe4805928180c09a18187e09008e41205960e4723902d1c120504d824943
  | 8, 8 => 0xae4cc7f3b1cd701324990fe9b37979fa9806048b0513f028e4583f1c8140d269dddab806
  | 8, 9 => 0xf0041239ac0187e061fc9e48929f01a7c0902cfe9e051fda47f3d1f8180a06a9018133b
  | 8, 10 => 0x338243d48008fc0a09800fe81521f818ec061c8265333a3c947e3f1ccac0c011f81a6205
  | 8, 11 => 0x4ce87f48491d87f3ea08fc0d3e0359e4f53992480b2b9e99e7d58030166a391cd3eac05
  | 8, 12 => 0x3f55a903f02d407f2f1fd700d61a4d1e6527ab0140c091fcfaaa391cd1e5c3f9a0e6974c
  | 8, 13 => 0xb0cb87e0993d640209978040a01974e8723f1cce00c3f3d4cc0c7604824723f9b9e80d56
  | 8, 14 => 0x28fcf555005847209b0d1c120602cfc0c00960d47e05030247e3f98ceeed3c00c928f46
  | 8, 15 => 0x3d540127a928fea4051c99c73311c8246b33a053c72091c9f87f3aa081413381f8164f25
  | 8, 16 => 0x93564195fa98e47e019fd1a8c05a78e5243f960e6d33202cea87469d51e70009c54c7f60
  | 8, 17 => 0x1c81a4a0599d34721e04d480a053b026487a04cae9137bb5307f3c04816775c048181206
  | 8, 18 => 0xaf8fc7e3f02d7e5628ab016d3331cd868d2e03014034904d7c7206048247205049d87239
  | 8, 19 => 0x9a8e64f2404826c0019f0fc0c051c8fc1333a08e40a0595d0256391fcbe8e39920143d48
  | 8, 20 => 0xacd2e7f43ab1d80d26a3d9ebf601ccbc122c034c4000102d040d27164b03c39a824ab039
  | 8, 21 => 0x1cc9c0b26028fe9206a98147e39954a2a6060481aed3ca78e65039048266f4c1fcd2d23f
  | 8, 22 => 0xa7ca00c3f1f816623f028e47e0904d840a06a3c9c0a011fcf87f311c81a6f4c1c8e4727e
  | 8, 23 => 0x944aa667604ca2703f1c8e472061a8fece053d54c0a39035207e3f000fc7205925800b2a
  | 8, 24 => 0x990fc7e39495264d2402d187e0904814014093c000a051fd487334928e696059987a553a
  | 8, 25 => 0x504723f958e6672f1f8169a091c8247e391c824123993824723f030327d25
  | 9, 0 => 0x1472391f8e472051f8fc7e051f8fc0a39
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 5 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 7 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 8 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 9 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 10 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 11 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 12 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 327 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 327 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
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
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1167 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1152 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1167 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152)))))))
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
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 437 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 432 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 437 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18446744043642734592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_113329__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_113329__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282366920913074859017819181390233600 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340282366366303584729039886419474040832 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18446744043642734592 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_113329__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_113329__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 10
    ⟨fun i => (40 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (11 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_113329__k12_aux
theorem PEqualNP.Outside.V_meta_113329__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920913074859017819181390233600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920913074859017819181390233600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_113329__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_113329__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
