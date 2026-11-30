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

namespace PEqualNP.Outside.V_meta_111070__k11_aux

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

end PEqualNP.Outside.V_meta_111070__k11_aux

namespace PEqualNP.Outside.V_meta_111070__k11_aux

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

end PEqualNP.Outside.V_meta_111070__k11_aux

namespace PEqualNP.Outside.V_meta_111070__k11_aux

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

end PEqualNP.Outside.V_meta_111070__k11_aux

namespace PEqualNP.Outside.V_meta_111070__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_111070__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_111070__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_111070__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_111070__k11_aux.BaseMask_aux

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

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfffff0f0c0c00000fffff0f0c0c00000fffff0f0c0c00000fffff0f0c0c00000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff0ff000000fffffff0ff000000fffffff0ff000000fffffff0ff000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xffc08000ffc08000ffc08000ffc08000ffc08000ffc08000ffc08000ffc08000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfff0fff080008000fff0fff080008000fff0fff080008000fff0fff080008000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffff0ffc00000fffffff0ffc00000fffffff0ffc00000fffffff0ffc00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffff0ffc08000fffffff0ffc08000fffffff0ffc08000fffffff0ffc08000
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

namespace S_54
def pairsG : List (Nat × Nat) := [(4, 36), (6, 22), (6, 38), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (32, 36), (32, 48), (34, 38), (34, 50)]
def r1sG : List Nat := [4, 6, 6, 16, 18, 18, 20, 20, 32, 32, 34, 34]
def r2sG : List Nat := [36, 22, 38, 48, 22, 50, 22, 52, 36, 48, 38, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37409468592164, 37460806870064]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000154000001540002800280028002844004400440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 5 := S_54.noCircuit

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 32, 36)] (by decide +kernel) (by decide +kernel) low_56

namespace S_31
def pairsG : List (Nat × Nat) := [(6, 22), (7, 15), (7, 23), (8, 24), (9, 25), (10, 26), (11, 15), (11, 27), (12, 28), (13, 15), (13, 29), (14, 15), (14, 30), (16, 24), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 22), (20, 28), (21, 23), (21, 29)]
def r1sG : List Nat := [6, 7, 7, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21]
def r2sG : List Nat := [22, 15, 23, 24, 25, 26, 15, 27, 28, 15, 29, 15, 30, 24, 25, 22, 26, 23, 27, 22, 28, 23, 29]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [20938083997208, 20920971237398]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xda86b9b4
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0ccccccccffff0000ff00ff00c0c0c0c0aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0f838798e7ffc000007fe000c03e646d6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d4fa3af9ae7ffeb7b55ffe954d23e64ed6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (7, 15), (7, 39), (8, 40), (9, 41), (10, 42), (11, 15), (11, 43), (12, 44), (13, 15), (13, 45), (14, 15), (14, 46), (32, 36), (32, 40), (33, 37), (33, 41), (34, 38), (34, 42), (35, 39), (35, 43)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 32, 32, 33, 33, 34, 34, 35, 35]
def r2sG : List Nat := [36, 37, 38, 15, 39, 40, 41, 42, 15, 43, 44, 15, 45, 15, 46, 36, 40, 37, 41, 38, 42, 39, 43]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [38513157285924, 38530270045224]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8638ead9
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000ccccaaaa0000aaaaffff00000000ff000000ff00f0f00000f0f0888800008888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c31ce661b5aff000001ff8003e0fe00318
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c35ce663b5affadef55ffa157e8fe02b18
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 36), (6, 22), (6, 38), (8, 24), (8, 40), (10, 26), (10, 42), (12, 28), (12, 44), (14, 30), (14, 46), (16, 24), (16, 48), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (32, 36), (32, 40), (32, 48), (34, 38), (34, 42), (34, 50)]
def r1sG : List Nat := [4, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14, 16, 16, 18, 18, 18, 20, 20, 20, 32, 32, 32, 34, 34, 34]
def r2sG : List Nat := [36, 22, 38, 24, 40, 26, 42, 28, 44, 30, 46, 24, 48, 22, 26, 50, 22, 28, 52, 36, 40, 48, 38, 42, 50]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [19834732554264, 37443828330532, 37443862796328, 22042345875992, 37460942002224, 19851912422422, 37469598134308]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb88e7d9f85d3f3cd55efed5e
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaab11111111111111100002aaa80002aaad555555544444444aaaaaaaa000000015554000155540002a802a802a802a805050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x88dd591aac6885
  | 6, 0, 0 => 0x34465
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffff03999bf00ffff8e666fc000001fe000000ff0070787
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b5557079999b00aabfdf777fe4aaac9feaa9249ff04f2787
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
  | 4, 0 => 0x54e17f71
  | 5, 0 => 0xa92b75249e7b792b7d4cefea516275354e683ff41c67ee0b1a3d9d910c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2a56
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 24), (16, 48), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 36), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35]
def r2sG : List Nat := [36, 37, 22, 38, 15, 23, 39, 24, 40, 25, 41, 26, 42, 15, 27, 43, 28, 44, 15, 29, 45, 15, 30, 46, 24, 48, 25, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 36, 40, 48, 37, 41, 49, 38, 42, 50, 39, 43, 51]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [38564698527792, 23120028047382, 37443643319592, 38573421506596, 37443710429476, 22041891114776, 14324069701647, 23150092818454, 20938555926552, 38564630242352, 38530473531432, 12125282509839, 36339903834660, 38564747683888, 20921376056342, 38513291964452, 19851457793816, 15440727650319, 15440997786639, 23120399312918, 37469614977316, 38539096234024, 15423817918479, 15423549478927, 15449351136271, 18730470807064, 23120028047396, 19834277402136, 23149992154648, 7726882493988, 20938083997208, 35236097239332, 23146135562264, 14349605544996, 12142110058520]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 25
  | 5 => 273
  | 6 => 981
  | 7 => 539
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa6935cbf8b19ec8eb19f4ece8ee06a7d0037a9dcd1fc7e6bc918cddb6ec2f86b69e6373ae8626bb998a284b8dff095c80a8d1d07a22c56b709d7a0d5f3a0cec48575fb034974e2f33e8961a2598df7e16e095c016bf0cb20ae560e2085b10a8026cba5f
  | 5, 0 => 0x3c5f2cdf3c4760d43c3a48c73a94268f39dfd9c639ab54ae388df78b37f4a58e377c4b0135d1dcfe35b59cdc3560231434f130b2345ba84b3436c43332a07f95323255413178faa63080e55e2f15c7dd2dce586a2d7ebc302c7164302bfbde1a2bf03e1a2975761228c6d613278f3b56272ce0d823f8598623d7adf822cc73a821fe4697202215df1ec5e7ce1a8bc9921a83699d1a7713181a38ff9c1a2ae06d19b3b0a616dc1db216bffea7146080ad10e4596b0f60b3180eee97650d213aee0ca2ed1a0c8beb030c64472b0c2d412b08f434fa089f211a0823c8c007c42ad4073a1d720706687f06085ffa04bf5d710310bf6400f0b06600a9c4da006981b1
  | 5, 1 => 0x7ae47e657ab4225a7a624c12799a26d4797be8cd7934cef9786cda8d778b99ba7657de3e75fb8b7775e6bf4774f214e17349e16871194b676f2c9d8a6e3941596d85a15a666bbc0165e762a6650ca1ca621ed03361a7efd9613548a96119520c6052409a5f816d2d5e81508e5d7ecf4e5d3e2b505d10b23f5cb74b345c9b2c295b87e9f85a7c6846584ebc06577de899571879bc55375a3b54d547a05497a79553e06a1153bfa5d453a6c755536daf9b4fdf06ec4e0e57024d9f58564b7f030e4996f451457a831343c730bd4366b70743242b02431a5e3d42a595b641cfc86a41909ef93fc5f4a33e746d7c3dfbf7843d0cd5773cdc796c3cc377453cc014d4
  | 5, 2 => 0xbb79e56bbace9758ba6f9589ba346190b9eca76cb8c0e233b7e8c48ab66a49ddb6293ae4b237ce27afd931c7afb44dafaf6d0996aea1f5c7ac46e983ab23472da9d6628ea8da27fca794b225a5aa8dbca5383035a44364efa36218caa2ff1743a130ca3ea114baaaa05f97a59e8beeaf9e49fd249d64c1f89b5e94369b1287bd9a8f4ab39a33ef0897527b6e969a75f09646789095ba346e95613d6494ea8c1b94533560930f032992f1ce3092a21c779229d0a4914558898f4176b68db6afda8d66e03a8c8a26a58c677e448a9410d58a710a548905fd7b88cedf79874fb40e8519e13d82e802f98237142980c8d1f280305ea07fb7fe207f234d0b7d99a40a
  | 5, 3 => 0xef4e1c2dedfb8761ed9cca53ed61dec4ec56c52aebaa81f1eb9dcd24eb347d01eaef2d25ea7c05c9e9cc74f0e8b2ff8fe78dac5ce6505bc8e620b098e52b3b7ae4f4cabae22d262ae139c1b8e0c36b2de05107dfdf094fb5de64330fdde63be6dd7fae41dcf14626dbcc7684d9359145d8d2c611d804fe26d74eca76d444f4cfd3ed4a53d38df7ebd34a6c37d242abc6d1c6de0ed1baa495d0c37d9bd021b86dd0017992cff6efa2ce3fa046cbdebb4ccbc8e553cbb77967ca3f2732c9627484c898c82ac84f4c88c81241abc6e7b483c4fe7a8dc45265afc3d32f37c3cabc5bc3190778c2d6d949c24399f5c23b97f4c00ebd17be20bb52bcfaf5f9bc44dfb0
  | 5, 4 => 0xffc7d4eefdcee95dfdc3f20cfda8bdcaf7c4505af6fe9623f68517d1f683ff5df65f1b45f5c06d78f5503066f4a5a62ef3baf9adf1fde5d0f1929ce2eff6af7cef739596
  | 6, 0 => 0xf856abc0f7738da0f7412130f6158aa0f47b66e0f08704b0efb67af0ef020780ee0df610e982c810e8c8ca50d8888730d6d42620d34f95c0cc2e2050c74b7400bddb75a0bd47e440bcd61570bb309740b61c3970b5b8e1b0b1419d90b0f9f020ae6da5a0ac447830a4d4e3a0a454e32097f42550979c5d9093439560915f23208a2b6c808a115d80868352708302b81081616210809b29b074099ab070b6e2706a21a960619292505a6f4c10599dcb40596b4520569bdce0558271f053532940496165b041f914003cfef0c03cd9a8f037a1cdf0336944e021284da01fdbd2d01b1704901770a73015be8b6012c0b210091daa40056d6c50012918d0010041b
  | 6, 1 => 0x1e819e0d1e794b881e5d2c7d1e1a4d491e135a8d1dfc4fb01df73b821de8a87b1db8c51c1dabad0f1d26047b1cb6d7d31cb356241cad14971c6a11961c512d171c4cec3a1c44150a1c30cd2f1bb968751b59c8011b4f49211ae554351ac9352a1aa84a411a9931a21a25df561a1ebdd119bb7f56196a804418917f94188213f717f9ae6217d4073617a0522f1788ef501783d36c16feec4316dc1db216a8c414164cdf4915a8287b158dc6c71497411e14668d02144090761415241213e13bee13c04fec13321ef3132ef2451308f5b912ea5eee12dc1a021217275511c4020c11bbe6541182c6e91174423e111976c610dec6e0108dfb00105dd58e0fb57c4d
  | 6, 2 => 0x310afcac30918162307917c8303ddc312fe6ad9c2fcb4fee2f6323d32f41c2c32f10bc9e2f0c6a642e6c35b72e3e0f752e1671db2da924992d7eac952d776fb92d37515d2cf5eb502ceb62442cb458b02bf4d4782bc998c72a9e0a962a78e5f92a2941c22a1cd32229e7238629d507462916daf828f16ebe2825e629281b2201274cdb8b26c9733126c5dee726962b922616df2125fac01625a5a00525999f732591c76d2533ccc924e7ddb02433327223f30f8223c61433235fe5c22352cdb522c1a5cf22be15832225bd2e21e938f621dc168d21d6d2582199873d214225a9202745e320179d6d200f924c200df5161fff84c51fc0ee6b1f6445561e96ee28
  | 6, 3 => 0x44e3171544b0f1484479c3844421a80f43cfd02243b3b11743a1de0c439c61584383eba24311031b42a762ad428ab6544203092541a5437d4197cdb141655cc94155dacd40eb2da740d12eb8408dc4304050975740437f4a3fea2dc83f42ea3b3f410f7c3f3151133efea07a3ef033963ee2816f3e28af7c3e0c90713dff49a73cd4bdc43cc117773ca4f86c3c4fdf293bcc4b8e3bb02c833b8c46933a8a13073a4b0b373968c6d6395f96ae3936b2b9389505f638787f75383ffab6376166623749568337085ff936f0090f36a8be833641940936090bdd3582312935389f97351634a534bd92e334b7dd4434a173d83385f82632a284ca31fe05c63187f2b3
  | 6, 4 => 0x54b3c6a054390c7b53f3a4c253de67c353d09e4153b9ba095363b5f55302a98252f4797452baea5c526d036a524fe4c2521743d951af8c1e51a88ed9518ce16f517cc74f5155418750e09ea7509e01d250287bbc501d12494fcc0b1b4f9d3a074f5a6fd74e08e71d4dc1c48f4d8440ef4cea2c554ce69ba94ce04b544cbf4ec94c93c45b4c56f9734c2526b84bb01ac64b7f030e4b6031614b3060ba4ae5e9754ac0968b4a5305234a4de9fd49a8c81149a50a45499b5245497b538d48eecd4848627fd3482de4204824f72847edb25c47dd2049476d8aaf4727a0e7467e0612465d31f0461f12b645eb319d45bcb0ae45b3e406459be4e145166e0d45097611
  | 6, 5 => 0x68155dca67fbac1267b43ff06771d2b667353b4c670d796266de3e696524191e64be282364af277c64721baa6456ddc46450c7736393b88f62f7b9d062ef45bf62d8cb5d628562b16175c9e860eb42a660c081b760b20f5b60a462ac603866285fae7b465f928da05f6df6ac5f31b6b85f0b08525ede85a65edaf67f5ea41ea85e46b5315e455ae35cd488115cb74b345c6e97165c3afc315c1cf0485b4948f05b3f5d3b5b37fcb45b13189c5aa828c35a58a22c5a28d6055a1bbdf8598c605259452015594090be58fcfe0258f2908d58e4233b58c109aa58bcfd2358a0de18586ecfa25862aae757ec45ed579565fd579318d65737fc8656c6742755604093
  | 6, 6 => 0x7608af6475a67d707590a84d758d45dc757305b775319faa74fafb6f74806771747f652874391d8f7423c9c273a4667f7398bb7d736157977341d9d67318cf6c71bdbdbd71ac95c3718d172871898f42715da114713df6f4704395356ff13af26fbb61236fb0589f6f98ca9c6f3c88e96ed844826e9fd2286e8b596f6e89a2ed6e08e9d76db91e576da2f8dc6d9722a26d70ac7d6d11c6576cc1acb76c78282b6c05751d6be26e9c6bdc8a896bb690b56b80cd876b769cfa6b6db09d6b082fac6a9ddd186a85f1cb6a7ad6976a74f2846a7357de6a4ef8b06a4c55d86a36bc496a0e41c86915d84d68f9a96968a6a9c3689eda76685c25216821124f681de9dc
  | 6, 7 => 0x87ecdb2d87846d87875b40d6873f21cb8723c6b685e423d285d6dadd85bc2eb185b4c93785a96e1084d9795884d37d12844d313284075be383db047682ee16fb82b7a6ee829693bd82771924823442e3822b0cab819b4b08817986fa816ac9d1815b9490812efbb8803ce6ed803453d880004ef87fa9e3fa7f7faf457f2c337c7eed801d7e6b005c7e4586f37da655b47d59dd037d1fbd707ccff87e7c83ec057c6e39e27beb015a7be78f457bd504fe7b94d03d7b59935b7b1c54007b18247c7ac58f187a98c0657a7ca15a7a27881779f7169d799527fc796125a87913e19c78cd510578c3dfb678888f6678434df877a5651f76f1123b76c9288c76b5d527
  | 6, 8 => 0x984976159728d8af971839ac96e3c84d96e1702f96d4e0ab96ccd29d9646789095a7389d956d0eeb9556267893ced2fe939cf211935f6e719350eb0d92f9ae4292e7f37792e7138a92c559d792b76db692b0680f920a199591996367919631ea9180cfe5917016bd9125b1f790c116f790551a73903926a68fe4167e8f648a5d8f39b3708f1475508e9d47588e8e3ec98e7bb3128e7a40d78e666b998e26764b8e1f5cec8db84dcb8da3b4098d32c3248c7d340b8c5af7a98c50b5c68bb907bc8b996d7d8b74e0048b6da3778b5be9dd8af05a4b8acb76338ac8737d8ac53f3f8ac1d5438a7a9db88a78f12b8a72c7c08a5e68dd895f19248923835e88bd9263
  | 6, 9 => 0xa6768364a655fa48a5e581dda5af4fc8a593ca83a58689f9a54ce73da544937fa53a2936a538771fa52c0a71a50b6406a4f2ff8ea4445f8fa406231da3e4c9d5a3dcfb7aa3898700a3257e37a3209d3aa306ec2da2fbc20ca2c78c72a2926a59a246da7da24554b3a1ccff31a1ba0f55a19e3635a172db3aa1232981a11d0016a0dd33daa0cf62bea0c6eeada0b15645a095373aa053d12da01f2f5e9fe39e249fa8567c9f75e3029f67cab99f4d72d69f1bbe409eafc1bc9e49fd249e2dbe589ceb49b39cbd126e9caa00249c3085c29c18e74f9c029e899bde260c9bcc1fa49b83b1ae9b5bb1f19aec013b9a7789889a201cbc9a0819a498e8341898643016
  | 6, 10 => 0xb76a8c4fb533f09fb530b720b4fd6111b4bbd07fb4a387b6b49c42f0b49410eeb48a8dc6b4081b57b3bd8432b3a6d903b354387ab34d8d02b34bd9ffb312af53b2d390f2b2b12285b244fabcb148adb3b0fc2df8b0d645dbb0ce6252b0790a9ab0502006afe42382afd931c7afb44dafaf250f46af197be6aeaa0837ae81d745ae7a07f8ae0e0b74adfd644fada61f2ead73e542acbd7c8bac614bdbac472fcaabd8c14bab857edeab6e7098ab48556baaff46a0aaebb425aa9955a5a9e38e12a94be1e6a8d2e752a87daad0a8758606a868e3a2a8527f85a84c9b72a831e22ca82bb8c1a826a19ea76b4f4da750f76aa73deb49a71ae4c8a6a00f24a67e52b1
  | 6, 11 => 0xc70a293ac6da70acc621d4a3c5c4841bc5b67d5fc5b0e675c585117cc57efd3ec5401468c52293c1c51c6a56c4ef7c3dc3ce5f6dc3bbccc0c3a280a4c395e637c393d79fc3866199c38116fec3654eabc34137aac3404222c2e4fb72c2de9579c2aec2d5c2ab2600c2613d87c23ae89fc234cf75c18412e0c16968acc1438dfbc1195d3ec0a3ee20c07ab3fdc03d124fc038b8c3bfe4abbebfbeaf32bfa3b8d5bf831beebf3fb643bf06a4a6beff635cbeebe6bcbd818ce8bd575833bd3ddaccbccc3fbdbbe3dce6bbd642c7bb61a7a0bb3a4e15baf230cfbab6ad22baaf0255ba62f125b9cf3440b8f3fceeb8adb01ab87632c3b848deaeb7d7aa90b78d828e
  | 6, 12 => 0xd8ab21d0d854acfdd8363e11d823bfdfd7f67c19d7d07f8dd753a2bad726daebd6eadf25d6d828a2d68ee414d666a11bd5994774d583480ed4cef92dd407bc65d3cc4582d3456b64d32d634bd304012ad2fb7215d2b65212d29d8d76d25cd3fdd24d01efd1f0de4fd1ddd35fd1adc1ced19c6925d123bec1d0bf8075d0708578d065fc6cd0642a29d031501cd0153111ce8f36dcce333771ce060e6ccdc808afcd95c2e0cd0f316cccf89c8ecca5e149cc705351cc5e2823cc1411e4cbfd5241cbed6a11cb975c33cb86109bcb849b92cb3e4944cafebd09ca33ecfcca285eb4c8e81636c85246a6c8357b33c81312a9c7dc65bac7bdbbadc79214e0c72b617e
  | 6, 13 => 0xe9358f1ce877ccc7e85192bee8436f09e77f0d19e75c23dbe756034ae74e08bce7267c73e718f86ce6fe5703e6fd220ce6afca08e699f48ce65553bee5ee6b45e5d3fff0e5c25c52e5b5ac45e59b1a55e57da34de542f83be49bc94fe44e1440e3fb0dd6e3ebbf23e3d806a3e3be1972e3128638e310200de2575ba0e23ff47fe20f3f10e1e4b470e1b4a468e17b1b18e15edf30e112c699e0db269ee03bb19fe01f9294dfd5ad07dfafae44df4a8428df4942a5df0c92cedecb2cc1de9ca9f9de82d87bde6cd2d5de3d101addce1171ddc337b2dda4518add9d9cbfdd77a033dd580b4fdcf9d80cdcda30d6dc5c1b9fdc1a28d1da605891da3fbdddd95b5a9c
  | 6, 14 => 0xf9adebb5f92f65fcf9127ccbf8d39dbaf8c88eaef84d81faf83162eff7ff041bf7ccf81af7c102abf760f6a9f7276be1f6de501df6ddcdfbf6d124f6f6ad8d7cf66207e1f63f4529f631abd6f59bd365f5232901f4217079f3d718b8f3680b16f35752b0f33afafaf308600ef2d509fff2d48a0af2b9d874f2158906f1dfc445f1cdfe8cf1b3eecdf18638e0f12be168f10e9bacf0666687f040f494f0102c83efff8e87efa703a7ef594c6aef3db384ef0d0ab4eedcafc2ee58d852ee297679ee1eed6dedc24080edc12b2eedbdde6eedacc239ec452a34ec356a9bec127ce9ec018a65eb9e1ad9eb917f20eb34d81feae824d7eaa37ad9ea108562e9b828fc
  | 6, 15 => 0xfe9be3d6fe42c9bdfdfc491bfdf4a2a0fdd88395fd965820fd03f230fceac4e6fc6939e5fc27dba3fbcfe9cdfb2514eefb0be4a2fae5e857fad88e93fa9321d7fa8e4e54fa80a179fa6851c8fa4df9e5f9e348d9
  | 7, 0 => 0x1c1160c61c02e4e51b9b06e31b96e8611b2750f31ae554351ada2b1e1acafc521ab4d574196939d2193ae90617802805168319a416629d121605923f15f358481512820214c25be714b7efae147be17a140ddc3213b478a21295c32811ea7c1011c4020c10ea9867108d2ef00fb8102d0ecd7e060e9d356b0de1f81f0db6ae630db3a33c0d359d660c56f7340bacb27f0a6e47250a4a180909d69a71093db68009213d8508bba70d088c92c2083ad7790766c93f07540f080716f6f90700687906d9735906d33f7406940e55063f5ebf0499b2c1046cf47e0451cc9a043b1bdf042f79cb0396e73d02c7e1c6025a06d301dd076b01c0cf2f013252b300f26ece
  | 7, 1 => 0x3a43de833a2919be38ff16643889bf72386dc675381d549c36252ae835db239335d7bc183582615734bd92e33471866a33ac49493357dd2732c6a5cf32ba0bc3323532a731dfadd331c32ec331b30d7c315f0dca30c2219f30b17a1b30a94148304644a52fdad6522f5de1ce2e0528a32df05a092d6782ad2cc710002c9d909e2c8c60822c7046ec2c6e01d62c4612372ad2a9b4290f7cbd28a5bcb426ebfa1426c74c0626c5dee726b60929265c55042616df21257200952472ac89244dff91241a19e72418c6f523f30f8223d0090123ca24ee225227cd21fbdc2d21f40ce01eb180c41e794b881e75c6c31e135a8d1d0c61251c8b4a7a1c7f660e1c4cec3a
  | 7, 2 => 0x5be34c245b8b47325b1760205ac80da45a785beb5a7232805a0f56b158bcfd23583d6cc157b2449a574ecf1555fdc57d555e780a54d9f8a654d8e41854552b86542b0a205390ad1952b235145252bd0d51726d4d509f8ca3509cfade4de98c734dda5d794cae6cf64c8d80f44c1021324b0d46544a7e3c9549d837ae49579d5149134c5c48a30f4847a51ae046cd9c5046bd3866467f515d45a5e8304541e848452bb7f644aae86243cfd02242a809fe422b9d8a4167ad0c41420d9741403734409f8ab4408d44063fd89f2f3f39563c3f11611b3efea07a3ef2c9303ed6aa253eca17bc3e28af7c3da2639c3cc117773c847ce43bcc4b8e3a9cdd1a3a842e22
  | 7, 3 => 0x7db0481d7da1ea0a7d4e05b97c3a52057c10b6727b901b097a98c06579fc07f6795af5387913e19c78e4f5a278684e6278101b43780e408477cbd18277bcf31077afb277773a3b4c76d9ecb1768bc931752b7531740bdf8c739f2b397278be2071e3fb2171bccea571631f67711403f86f36b6b86f0e63416f014b916ef35e706ee55b736e85e98a6e52937b6d7b8cdc6d5d4dc16ca96ae46c3cda7b6ba4e8a06afb3f026ad542766a75398c690b0d3968e6a66068b3dea467108e52660e5a6c65962e4f659019af655e0be1652df3b56438425e6271ccbe61d2dd3a60c081b7608a602b605485335fb6eb3b5e9121b85e8da9895d322de45d017f515ce56046
  | 7, 4 => 0x993e76f198a6ec68977c745d96ccd29d9668f5c095feb81b955b050b95546bd0950b535294ea21509492ddb2938a46819125b1f790dec3a290dbaaa2906c6bd9902d5b0c8fe4167e8fbe19f28f66a91b8ed4acb68e82677f8d8425078d0214918cac4f718c0b847c8b9a7c8c8b607f798b1d15ca8b02f4388af19b8f8ae474e18a78f12b895dd9a188c8f86088ad1ada878389bf875b40d687052ecb866463d685db428985b3ccb1859d96c6853493fa851ab28284fccbd184937bae84013fe783b6b8fb83b31a7d83a643c383490ab0824f20f6824ebd76816845138128f3f380e7474a80e1781880d5b09b8077f719807372d0806485287f82a65d7dd7bdf5
  | 7, 5 => 0xb1838f47b1107f00b0b62913b0b06ff8b03b1c5fb01efd54ae08364cadcd7c31ad7136f2ad052152acd99b96ac911da0ac719787ac0f0adeaba7945fab2fae5aaadb6b4aaabb0592a9bb98f1a99d0106a9536d8da8fc3611a8aceb64a89cc5c6a888922ba831e22ca7de7870a7cc66c2a77550a7a68bd339a660e085a64e8b36a60dcd63a5ef1c78a5dd0329a4ef5610a4234630a4072725a3ac4ce7a304b735a28ac186a240ba31a1232981a0c6aa12a0b15645a06ff038a065672ca039bc45a02c3f059fab6f719f439daf9ef0436e9e60f45a9da346aa9cee05e09c26fc249ba011c39b9526e99b5cbbda9b0132a199ca9ecb9990e4099974c4fe9972845b
  | 7, 6 => 0xd3bd1fd5d35f5289d2c7c583d271ba71d2598addd24ac501d175aa0ed031501ccff609b7cfa211b3cedaf033cd95c2e0cc5e2823cb78c448cad7f953ca373dc7c9d81675c98e47ffc972257ac88a5cb4c7abb727c75b6fd1c6ddbaddc66c1ee5c5c9e9aac58557c3c5825014c575c09bc52293c1c3a280a4c3753fb4c2d474bfc2c42a54c2157f87c18ac36bc060a091c02871dec026c9e4c00c52d3bfde371dbf75efa6be769f18bd22ccf9bd15572dbc1d1430bc00f525bb67b744bae78f97bab4727aba11faf3b9653685b7f96484b7794bf6b772dcf2b749d50ab72db5ffb6270e0bb57d0e0db40748eeb3eb29e3b3bd8432b1a2b464b1914e94b1869559
  | 7, 7 => 0xf1dccc71f029071eeffdf0edef2e9b0fee9658e8ee18b783ee12c54dedfb11d3edf6a642ed6973f8ece046c1ecdb2a90ec4ae460ec35abcbec1da970eb406b8feace13c6eac36ef1eab44034ea982129ea5d6b67ea3d5493ea15debbe9a376e3e9877a69e9208258e78c552be72b167be6fe5703e604fcffe5f2c308e5d6a3fde50d18f3e407de2ee27e82b9e2760958e270dbe5e183f5d5e173acfee159424fe03bb19fdefad26fde8d3599de6a2f18de53bb01de355179de1a1845dce9ce0ddb9c4d56db2c04c2dabcacbbdaaf4034d8b0cf2cd80bd091d7ec2092d79dcb49d6dad02ad6363344d5f72ec6d5a65f81d5994774d43a869fd423db70d41e6794
  | 7, 8 => 0xffcabaaeffb3f673ff8bb191ff123350ff0a3806fe83ae67fe6ba077fdf4a2a0fd76da79fcd91e0cfc8f5eb8fc4e4806fc327fb3fc19ae89fb32252bfab21684fa7850b9f96b12aaf84d81faf8037aa5f7096ae6f61649e1f5fa2ad6f5a51193f3b2e47ff2c5148df2628577
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871debc1d1430ba47a138b91fed18b749d50ab40748eeb1a2b464b158ad0fb03b1c5fa7eb8b52a4234630a0e187959990e4098ff96af68f8b65ae77cbd18269904ec969742fbe62a89ff75d017f515a785beb49134c5c46d9577144efaef63ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e01957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff000000ffffff00ffffff00f0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000f0f0f0f0c0c0808000ff00ff00ff00ff
  | 0, 1 => 0xffff8080ffff8080ffc0ffc0ffc0ffc0ffffff00ffcccc00ffffffffff00ff00ffffff00ffff0000f0f0f0f0f0f0f0f0cccc8888cccc8888ff00ff00ff00aa00
  | 0, 2 => 0xfffffff0ff00ff00c0c0c0c0c0c0c0c0ffffff00cccccc00ffffffffffff0000fffff0f0c0c0c0c0fffff0f0ffff0000ff00ff00ff00ff00000000003f3f3f3f
  | 0, 3 => 0xffffff00ff00aa00f0f0f0f080c080c0f0f0f0f0f0c0c0c0ffffff00ff00ff00f0f0f0f0f0f0a0a0ccccccccccccccccffffffffc0c0c0c0fffffff0ffff0000
  | 0, 4 => 0xfffffffffffffafaffffaaaa00000f0f0000ffffcccccccccccc8888ffffaaaaffffaaaa0000ffff0000ffffa0f0a0f080c080c0cccccc88cccc8888
  | 0, 5 => 0x88cc88cc88cc88cc0000aaaa0000aaaaffffaaaac0c08080a0f0a0f0a0f0a0f0ffffffff808080800f0f0f0f0f0f0f0ff0f0f0f000000000fffff0f0aaaaa0a0
  | 0, 6 => 0xfff0fff0fff0fff0fff0fff0aaa0aaa0cccc3333cccc3333fffffff000000000ffffaaaaffff8888fff0fff0ffc0ffc0a0a0a0a080808080ffffffffaaaaaaaa
  | 0, 7 => 0xffffffffcccc88883333777733337777ffffffffffaaaaaaffffffffffffaaaaaaaaaaaabbbbbbbb8888888888888888ffff0000ffcc0000ff00ff00cc00cc00
  | 0, 8 => 0xffffffffaa00aa00cfcf8a8acfcf8a8a5555555555555555fff0fff0c0c0c0c0aaaaaaaa88888888fffff0f0fffff0f0ff0000ffff0000ffffffffffcccc8800
  | 0, 9 => 0xcc33cc33cc33cc33ffffffff88cc88ccaaffaaff88cc88ccffcc8888ffcc8888ffffaa00ffffaa00aa00aa00aa00aa0088c888c888c888c80f0f0f0f3f3f3f3f
  | 0, 10 => 0xffffffffccccccccff00aa00ff00aa0055005500550055000000555533337777ffff000000000000ffffaa00aa00aa00ffff8888ffff8888ffff0000cccc0000
  | 0, 11 => 0xffffaaaacccc8888f0f0f0f00f0f0f0fc0c08080c0c08080a0a0a0a0a0a0a0a000000000cccc8888000f000f00ff00ffffffffaaffffaaaa3333333333333333
  | 0, 12 => 0xfff0fff000000000aaffaaffaaffaafffffff0f0ffffa0a08080808080808080ff00ff00ff00cc00cccc0000cccc0000000000ff00ff00ffaaaaaa00aa00aa00
  | 0, 13 => 0xc0f0c0f0c0c0c0c0ffffa0a0ffff8080c0c0f0f0c0c0c0c0ff00ff00aa00aa00fff0fff0ff00ff00fff0fff0ccc0ccc0ffff8888cccc8888ffffa0a0cccc8080
  | 0, 14 => 0x555500005555ffffaa00cccc8800cccc8800cccc8800fff0f0f0ffc0c0c0fffff0f000000000cccc8080cccc8080ffffaaaaeeeeaaaaf0f0f0f0a0a0a0a0
  | 0, 15 => 0xfffff0f0ffffc0c0ff000000ff000000c8c88888c8c88888ffccff88cccc8888cccccc00cccccc00ffff00000000ffff000000005555555588cc888888cc8888
  | 1, 0 => 0x33337777ffffffffc8c88888f00ff00ff00ff00fffffffffc0c08080fffffffff0f00000ff00ff0000000000f0f00f0ff0f00f0f80c080c080c080c0
  | 1, 1 => 0xffffaaaa00000000fff0f0f0ccc0c0c00000777700007777ffffff00ffffaa00ffcc0000ffcc000088888888cccc8888ff00ff0000ff00fffff0fff0f0f0f0f0
  | 1, 2 => 0xcccccccc33333333ffaaaaaaffaaaaaa7733773377337733ffffffffa0a0a0a00000000000ff00ff000000ff000000ffffffa0a0ffffa0a0ffccaa88cccc8888
  | 1, 3 => 0xcccc0000cccc88885f0f5f0f5f0f5f0f0000000000ffffffffffffff888888885555555544444444000000ff0000ffffffffffffcccc8080000000000000ffff
  | 1, 4 => 0xcccccccc00000000aaaaaaaabbbbbbbbbbbbbbbb00000f0f00000f0feeeeeeeeaaaaaaaafffffffff0f0f0f0ffffc0c0c0c0c0c0ffffffffffcccccc
  | 1, 5 => 0xffffaaaaaaaaaaaaf0f00000f0f000000f0f0f0f00000000ccccccccc0c0c0c0fcfcfcfcfcfcfcfcaaaaaaaaaa00aa000000ffff0000aaaafff0f0f0fff0f0f0
  | 1, 6 => 0xaaaaaaaaafafafafff00ff00c000c000ffffffff33333333ffffffffff00aa00ccccc0c0ccccc0c0aaaaafafaaaaafaff0f0f0f0f3f3f3f30000000033333333
  | 1, 7 => 0xffccccccffcccccc00000000a0a0a0a00000000088888888ffffffffc8c8c8c8aa88aa88aa88aa88ccc0ccc0ccc0ccc0fffff0f0f0f0f0f0ccccc0c0c0c0c0c0
  | 1, 8 => 0xffff888888888888cccccccc00000000ffffffff000055553330333033303330afafafafaaaaaaaa000000005f5f5f5f0000000077777777ffff0000ffff5555
  | 1, 9 => 0xcc00cc00cc00cc00000f000f000f000fcfcfcfcfcfcfcfcfffffffff0000aaaa00000f0f0f0f0f0ffffffffffcfcfcfc33333030333330305555444455554444
  | 1, 10 => 0xffffffffffccffcc3333333330303030ffffaaaaff00aa005050505050505050eeeeaaaaeeeeaaaaf0f0a0a0f0f0a0a0ccccccffccccccffffccffccffccffcc
  | 1, 11 => 0xaaaaaaaa80808080afafafafafafafafaaaaaaaaaa88aa88aaaaa0a0aaaaa0a0000055ff000055ffffffcccccccccccc00000000ffffaaaaccc0ccc0c0c0c0c0
  | 1, 12 => 0xf0f0f0f0f0f0c0c00000333333333333ffffa0a0a0a0a0a0f000f000f000f0005555555555005500ffffff00aaaaaa00afaaafaaafaaafaa00f000f000f000f0
  | 1, 13 => 0xffff0000aaaa00000033003333333333fcfcfcfcccccccccaaaa8888aaaa8888f3f3f0f0f3f3f0f03f3f3f3f3f3f3f3fffffccccffffcccc0033003300330033
  | 1, 14 => 0xffffffaaffffffaaa8a8a8a8a8a8a8a83030303030303030c8c8c8c8c8c8c8c8ffffffffffff88885544554455445544aabbaabbaabbaabbcccfcccfcccfcccf
  | 1, 15 => 0x8800880088008800fffffffff000f000ffffaaaaf0f0a0a0ffffccccffff8888aa00aa0088008800a000a000a000a0005555550055555500f0f0f0f0f0c0f0c0
  | 2, 0 => 0xcccccccc88888888f0f0f0f0e0e0e0e00000000055ff55ffaaaa888888888888ffffffffffffccccaaaaaaaaa0a0a0a0ffccffccccccccccffffffff55005500
  | 2, 1 => 0xffc0ffc0c0c0c0c0ffffeeeeffffeeeeaaaaaa00aaaaaa00ffffffffeeeeeeeeaaffaaaaaaffaaaaffffffffcccc0000aaa0aaa0aaa0aaa0aafaaafaaafaaafa
  | 2, 2 => 0xffccaa88ffccaa88fafafafaaaaaaaaa0000000000005555fffff0f0ccccc0c0000000000f0f0f0faf00af00af00af003333222233332222fffcfffcfffcfffc
  | 2, 3 => 0x5555555550505050ffffffff303030304444444444444444fffffff0fffffff0ffccffccaa88aa88ccccffffccccccccffff4444ffff4444ffccff00ffccff00
  | 2, 4 => 0xccccddddccccdddd0f0f0f0f0c0c0c0c00005f5f00005f5fffffffffffffaa00aaafaaafaaafaaafffffffff44444444ffaaffaaaaaaaaaabbbbbbbbaaaaaaaa
  | 2, 5 => 0xffffffffcccccc00cfcfcfcfcccccccc5555505055555050ffffffffffaaffaafffffcfcfffffcfcaaaaaaffaaaaaaffffffffff50505050ffccff88ffccff88
  | 2, 6 => 0x3333000033330000000f0f0f000f0f0faaaaaaaaffffaaaaaaaaaaaaaaffaaffaaeeaaeeaaeeaaeeccccccccc8c8c8c8ffff5050ffff5050ffaaffaaffaaffaa
  | 2, 7 => 0xcccccccccfcfcfcfbbaabbaabbaabbaafafaaaaafafaaaaaffffeeeeffffaaaaffffffffeeeeaaaa000f000f0f0f0f0f0000f0f00000f0f0ccccc8c8ccccc8c8
  | 2, 8 => 0xaaaaaaaaa8a8a8a8fffffafafffffafaafafaaaaafafaaaaccffccffccccccccaaaaaaaaaaaa8888cfcccfcccfcccfcc3333330033333300ffffffffccc0ccc0
  | 2, 9 => 0xffffffffffffa0a0fffffffffafaaaaaffc0c0c0ffc0c0c0bbbbaaaabbbbaaaaffff5500ffff55000000555555555555cccccfcfcccccfcffffffffff0f0a0a0
  | 2, 10 => 0xaaaaa0a0a0a0a0a05550555055505550bb00bb00bb00bb00aaaaffffaaaaaaaaffffeeeeccccccccffffffffccccc0c0aaffaaffaaaaaaaaffffccccaaaa8888
  | 2, 11 => 0xccc0c0c0ccc0c0c0fff0aaa0fff0aaa00000333300003333cccccc88cccccc8800000000c0c0c0c00033333300333333f3f0f3f0f3f0f3f0fffffffffafafafa
  | 2, 12 => 0xcc00cc00cc00cc3333333300000000fffff000fffff000eeeeeeeeeeeeeeeecfcfcccccfcfccccaaaabbbbaaaabbbbffffc0c0ffffc0c0ffff0000ffffaaaa
  | 2, 13 => 0xffff00000000ffeeffeeffeeffeeffccffccff00ff000f000f000f000f00ffffffffffffff00ffffffffcc00cc0000ff00ff00000000fafafafafafafafa
  | 2, 14 => 0xffffccccffff0000fffffffffff0fff0ffffcc00ffffcc000000ff000000ff000000cccc0000cccc3300330033003300fff0ff00fff0ff00fffafffafffafffa
  | 2, 15 => 0xffffffccffffffcc00000000f0f0f0f000ff000000ff000000000000ff00ff000f0f00000f0f0000fffffffffffff0f000000000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x503e0a0d200006020f0010000703074088000a070361a4000642404002000321808811000140b858088000385414044000502611022000241102041006060783814a00038341404400030160a04a0000602040150000703014088000180802004
  | 4, 0, 1 => 0x10440227400030301602200032260904500019088104a8000a0701424400064242308a0000611008890000301084008000602c14204
  | 5, 0, 0 => 0xd004110b0114060f01038220a60001c0c1a020a94000301020361a50000c0409150014000319808220550000c0432088c540030018440a22500008142f0009d4000308814442e50000c5a0208829400020886858275000ac06020881540002088245427500064042902001400031400822165
  | 5, 0, 1 => 0x503242088114000320828340450000c2423088594004001808220a5000fc0602088a940003088287c225000f40e06050694003c0a070141a50000c0411028ed4000308814082250000c22051d089400031c8e0140450183c04370885980003010d8221650000c04080d0a940003088286a045
  | 5, 0, 2 => 0x50380a0d12940003010148a0050000c4602088054000301028920050000822042409d4004701808220550000c72110510d4000301014860050000c04110511940002088148a27500008100a0d09d4000301020140950000c04440881140002088148627500050380a0b011400020502400275
  | 5, 0, 3 => 0xfc06020500140003010440a5550000c4602028014000308858082550000c0411051514001429844361a500050a411050694000328940220a50000c040a278114000301010900050013806020882940003010289a0050000c044c088294003f01044142750008c04110289d4064b010dc22166
  | 5, 0, 4 => 0xc80c04320881180002089783404501818041105175800140e028345c500008220a1396d4000301058085a5000fc0602088054000c2c82c141a500050380a021614060607844141660015c06020886d40003010dcac1650000c221b0d08940003088285e2250000c041616001400031304822165
  | 5, 0, 5 => 0xc04080509140003010b0b000500008220a1f09d4005108828c427500050141a021854000308814942250015c06021600140002088147427500064240208811400140e02834605000644602088a5400030d0b0002250000c220a2e8894000c0588c141a5000c0060202801400032f808220a5
  | 5, 0, 6 => 0x1580c040e088298000308814b82250006404670881140003010440a6650000cca02088594060601038146460181804320281182803010440a4a60000c040a1f0014000328828c400500050381a020a9400032f808220550000ca06305011400031c844143a50000c040502001400030101474005
  | 5, 0, 7 => 0x8221b0d09d40002088285e275000640602089c140003011bc080050a00c9611050598000337008220550000c226d020894000301044d80550000c46023585940003011a8225c50000006020880500007010443a0450000cd2020882941803010c80a0460000c7211028114000334008220a5
  | 5, 0, 8 => 0xc0411029e54000301028f00050000c220a1208940003010440a7750000c04112b0154001429844142450000c460208921400033b008220a50000c665008829400030106c340050000c220a3a88940003011d0220450000c16110508140014398442c0450000c220a39089400033880822055
  | 5, 0, 9 => 0x64e602088114003001808224850000c0c7e0281140003010448c2a500008220a0489d4000301028ba00500008220a3e89d40003011f0220a50c80c9602088298000208814942750001c0c0a3d8114000718018141a50000cbe1105089400020d0b000275001e8220a0d0114000208828ba275
  | 5, 0, 10 => 0x2100602088294000301044144d50020cae42088114000c0120814095000648e02088294000208814b82750000c0a04000894000308a04340450000c042c40001400030980822045019fc0432088118000c058282c0450000c040a048014000301028fa005000440a041109d400030101494005
  | 5, 0, 11 => 0xca2020881540019088a408225000082229020414000244828340450000c22700b0894000301220220950000c2205188894000301044148750000cbe02088a94008601808220a5000fc0602088294000311808220550000c040a4000140003010dc225d50000c04052e001400030121434045
  | 5, 0, 12 => 0x50380a0d1154005701808222c50000c040a3a8014000308868582250000c040a390014000328a2c220a50000c96020881542803010440a3160000c2209150894000208829142750000c30110b0114004e018081400500008220a3a89d4182b010441416600008220a3909d4000c0582808585
  | 5, 0, 13 => 0x2c141a0224d4000705068089250000d2202088154000301028480050000c04900882940007030282c045000fd1e02088294064201038226460017c04110509d4000301238220450000c220a312354068c01044141660000c241602001400030b8082c04500008220a1209d40003050bc00225
  | 5, 0, 14 => 0xc14090008940002088292e045000080a040009d400030118c0a0450000c1611050254000301258220550000c040a4a80140003010dc227250000cd61602089400110502444275002500602088154000c05868082a50a064041105129800032f808140050000c2a7e05011400030102014165
  | 5, 0, 15 => 0x1c0411028114000c0119c2c0450000032120881100003010bc540050015c0602040294000605068089d50000c2205228894009c01808220550000c100a0d08940003010440a9b50001cae06050114000c05068089a500050a608050694009901808220a50000c2205218894001c0506808985
  | 5, 1, 0 => 0x51421105011400030101462005002800e060501140002089c02c2750000c8402089754003c0180822055000fc06110508940003118440a2250000822051889d40002088293e2750000c041a4f001400140e028343a50000c0408051614000301014cc0050000c220424089400070302808585
  | 5, 1, 1 => 0x3011c02c005
  | 6, 0, 0 => 0xc240a0d01000c0001044144513a9d80642010382216023800061105068122260015c0602088294ac0001044145813a99800030882834a5113000ae03010440a4a60025006020506800c000188c04112c0a980003010442c045230007a0701044141a60000c040a5186800c000188c0411050918000208814340413b00144111486808226
  | 6, 0, 1 => 0xc04115881160c0001abc041105161800300190822ae0d300006020885808ad60000c04050d01000c002b80c0411052a980003010dc22ac023000061155858082260000c220a0d2a844c000188cbe0208829800030104414162ab0000623010282c0060000c220a0d08952c002b808220a2189d8000254044340413b000ae030104414096
  | 6, 0, 2 => 0x10804110b0104ec005a00c0411050698003001844342a11300060030104414b360000cb20b0882834c000c80c0411020a98000301044141a59300006110d0a8442e60015c0411051144ec000181804110281180057018440a04113000064b010441475600044141a228884ec00019fc0411028118000001808220a2ea80138020882834276
  | 6, 0, 3 => 0x8220a5d0104ec0001ae404115c0118000205068cc0013b00060030104414b060000c0411050696ec190180822b605011c003001044141613b000ae4701808220a60008c04110509d4ec005a808220a022c1800000180822052528008e0308828342260015c06020510c00c002b8c00602088a98000001808342c00280006111485808226
  | 6, 0, 4 => 0xc0437088588ac002b80c0411029718003c01808220a04b000062308828122260015c06020511400c001800c04112c0a980003488086e110d300000030104414095000c006020882848c000182834450008980e030104414160238013803010283400600000060208828faa000104414452c09d800bc01808220a02300004110506976276
  | 6, 0, 5 => 0xc04110281000c001800c04bf08829800030588c220a0d30000602052e80800600050a6110d01054c001800c040a0b00180000018440a04112800069101044147260000cd60a0d01044c002b88c04110509d800020882834275f30008e030104414586000f00411050684ec0011844141a1109d800020882834275eb00006420105808006
  | 6, 0, 6 => 0x15c06020881054c000188c141a000898005701808223a15300006020882808c460000c04110d30c54c0011808220a2c09d8000308868082a11300006110d0e8542260003006020881408c004a00c0437088698000301044141a61300006020882834c160000d80020882834c142380c041105069c0003010288a5800300006230104414056
  | 6, 0, 7 => 0xc46021b8442cc0001808220a022c18000301044143a5830019403010440a04600008220a0b0104ec0001808220a0232580002088282c3a13b00006020882834c860015c060208828aac002b80c4602050018320301038220a02380006c701044141a60015c040a6301000c006280c0411050698003c01808141a003000061105068aa226
  | 6, 0, 8 => 0x15c060208829a6c000a00c0411028118000208829a41a13b00006063f028f60460000c04110534408c0001b4014cf020898003001818fc0a0d300006020885808ce600008221a1509d4cc000104414cd0209d800cc01844141a113001065701044140460000c04370882812c000000c0411029714000301044340465b00006110505894226
  | 6, 0, 9 => 0x35c06020882874c00019080411028118000301044141a3cb000065f01044140460000c040a0b01000c000180814161d0018003008828342213b00006020882808d660000d5e020886854c000c808220a0209d8001105068442e13b00006d501044141a60000c041105068eec0001044141a6a09d800030104414552c3000062301028b0006
  | 6, 0, 10 => 0x6406020501000c0001ae4041a0200180003050680022173000600208828b02760015c060208829bac0001808141a6a0018000328809a0110530500602088282c4a70000c040a6906800c0001044141a6e09d8003001808220a02b00006020882834db60000db402088288ac0001808220a0d365800030122022d802300006020533408006
  | 6, 0, 11 => 0xc04110d38454c000104414700d09d80003010440a0458300006020b01000e06000c006021b8442cc000184414162e0898001901808220a6fb0000411050e84ea760015c60030102800c000190804110b1918000301044141633300004110d378542760000c040a0d0bc00c001800c141a0008980002088688a2a13b0001802410282c046
  | 6, 0, 12 => 0xc041105011ccc000188c0411048a98000372808220a0d3000ae0308828942260000c041a6f0a800c002b808220a1d09d80003010688a2a003000043772068082760000c3802050688ac000882834041109d80030018081458003000220a0d0e8442760000c220a0481044c0001808220a0d38d8000371008220a0d30008e0301044342a6
  | 6, 0, 13 => 0xcb2020882834c000182834040008980003050687400113000061105128b022600008220a021604ec0001044143a2c09d8000001808220a3aa800060207044143a60000c460208828f6c006b80c04110281180014298283404003000062801044141a60000c040a3806800c000000c0411051c94002301044342a13b00006020501000a76
  | 6, 0, 14 => 0xc46020882958c0001808226c050598000301044345c6730000602440442c0460000c04110d15454c000188c041a15001800020882834a513b0000003090442c045000c00602089c02cc00018091611050e980003010dc2216023000ae032f808220a60000c04370885874c002b80c040a020018005701808143a003000ae0301045ce046
  | 6, 0, 15 => 0x822ab0b0104ec000188c041176829800020882834aa13b000188205068082260000c040a0216000c0001808143a2c001800030882834ec113000060208bac085860000c220a023a844c00018086e116906980003010447005023050ae0301044144a700008141a0009d4cc0001044141a0489d800e908828c40413b00006020882874e86
  | 6, 1, 0 => 0x64060208828c8c00018086c110506980057010440a0413b0000602050694a0060015c06110517044c0001abc040a0d0018003c01808220a123000ae0301044146660000c0411053c008c000c80c043708811800a2010a4340400300000030104414245000f006ef0882834c0001808220a023b980003088283466113000ae030104414ec6
  | 6, 1, 1 => 0x28806020881408c0001818041105025800030104414662c3000600301044147b600000065f0104414a0023808220a0d09d8000c0120814042c300006110b010542260000c2a020882808c0001808220a0d3c98000301044141a78b00006020506812006000c004110d0a84ec0001ba4146202001800140192c220a0d3000280301044361a6
  | 6, 1, 2 => 0xc0437089c034c0001809a011028118002301044140913b000ae031c844140460015c06020281000c0001808220a0d23580003088294a581130000642010455804600008141a228004ec000188c0411053d5800b5018441404113000061105170b02260000c22cd020a844c00018095616020018000311808220a7a3001e60301044141a6
  | 6, 1, 3 => 0x411028104ea0001b680411050e9800030104414163bb000041105069f42760000c04112b0282cc000180822b10d0118004701808141a00300006020882834f960015c060208829ecc001800c0411052b1800570180822f8023000060214858080060000c046b0885808c0001bdc0456050698003001808342a003000061105069ec226
  | 6, 1, 4 => 0xdfa020882834c0001844344a150898005701808226c053000280348844141a60000c46020502400c0001bf00411050698000208868082a13b00004110d0e8542760000006110502444a002b80c0411053ed80003088283464113000061136028342260000c24230882834c0001a20221a02089800030104414163cb00004110509d4ebd6
  | 6, 1, 5 => 0xc048808810b0c001800c0411053d18000301044144a5830000003010140800500008220a0b1284ec000600c0411050258000321008221622b000061105069fe226003f806021b86808c001f80c041105069800031180822050d3000ae0301044942a60027006026804414c0001044141a2a89d8002301028340013b00006020882812006
  | 6, 1, 6 => 0x9040a0d01126c00019f8141a0224980003088296604113000062301404220a60000c041a020a800c0001818fc0a0b0118000301068742a003000061c01028343a600009a00a678104ec002b80c8411570118003001808220a7ab00004110534c342760015c06710104414c000188c0408050698010001808220a0d30000602089b014586
  | 6, 1, 7 => 0xc0060208c1834c0001808220a1dac18000301044141a82b00006da01044150460000c040a6986800c0001898041105069800032108c04110b300006110501044b06000441416020884ec002b80c0411028c580003010282c4a003000ae0301044150260005006020882812c008180ca011050118005701844082a11300006110506a04226
  | 6, 1, 8 => 0xc220a0d088eec000188c0411052e98000308958141a11300006110d17054226000fc06230104414c0001844141a848898000350808220a02300006020506a100060015c06020882a0ec0001808221a330a98009c01808220a31300006110506a0e2260000c22042c0a844c00019080411050258000c012083404153000060b088282c046
  | 6, 1, 9 => 0xc04110517160c0001044144a13a9d80002088282c5c13b002180301044150760000c220a0d088f2c0001808141a85801800030505808001130006003010440a1a60015c060208828eec002b80c04112b0298005701808225c153000ae030104415096000c0040a0d0004ec000183c0411050598064b010dc220a0d3802140301044143a6
  | 6, 1, 10 => 0xc006025404434c0001808220a2c1dd8000311808220a88b0000602089581458600008220a048104ec000000c0411028c54003001808100a0d3000ae0301044150d60000c05100885808c002b88c041105319800030143c220a023000060208a08140960015c060208828f2c0001c38041105025800000602c141a02280006110506a1a226
  | 6, 1, 11 => 0x4414041109d4ec000180814162e0018000301028342c003000062609044141a6000640602088288ac0001ae404110d115800038a008220a023000ae0208828942760000c041105160f2c0001044521a0244d800000c80822290228002803210442c0460000c04110d44854c0001844141a02095800000180822700b2800220a0d12844276
  | 6, 1, 12 => 0xe32020882834c000102834040009d8000205068740013b000041105128b02760000c05180882874c00038c004110506980003010281204003000062301044141660000c840208ae808c002b80c0c7e05011800030145c220a0d3000600321008221660000c220a0d0894cc00018462c0a0d08980003010dcac0a0d300006020882835156
  | 6, 1, 13 => 0x8220a2e09d4ec0001818fc0a021618000301044fc0502300006028d844141a60000c04370885894c00018082205020898005708828082213b000ae0301028940060000006020882454a001800c0411052e9800030102834042d300c0c02088282c6470000c04113606854c0001844151a020898000305068940011300006230104414cd6
  | 6, 1, 14 => 0x602050bc00a002b80c0411054758001105010b02213b000060228044144360000c040a2516000c000a14c220a0d115800020882834ec13b0023c03010441404600008220a023a84ec0001844141a8e8898000001808221a162800320311808220a60000c043708ae8b8c000184414050208980003088283443113000071c010442c046
  | 6, 1, 15 => 0xc220a0b19044c0001808220a90161800032100822160230000642010442c3a60015c060208829bcc0001b40220a1d089800030584414042c3000061105069bc2260015c0411051704ec00018dc2216020898000328808220a0b3000ae03050100022600044141a2e0884ec0001808220a0d47d8000301044141a4db000041105068cc276
  | 6, 2, 0 => 0x2d40411050104ec0001a3c041105025800032100822d20d3000041105170b0276000fc06020882808c000188c0411028118000301044141a91b002440301044141a60000822cd020a84ec00018280858000898003001808220a0b3000060290844141660000c4602088294ec00018081404750018000301044082a58300004110b01054276
  | 6, 2, 1 => 0xc046a0882808c0001808221a024998000301044342a3bb00006021b8442c5c60006406420104408c000180822560d0a98000311808220a1f3001440301044140960000c04110506a4ac002b80c040a2e00180002088294a5813b000064b0104414166000c00602088299ac009200c0411050698000305068b8001130300602088282c647
  | 6, 2, 2 => 0xc04d00882812c002b80c04110290d8000301334082a00300006020882a4e7760000db4020882894c0001808220a02445800191800c041105300006025f844082a60000c22ae0d01148c0001808221a151e5800570188c041105300006020b010540060000c38020505808c000188c0437720698003c01808220a0d3000041105069ec276
  | 6, 2, 3 => 0x5006020882848c0001cac04110b0118000208868942a13b000060208828352a6004a406020882834c000000c046b0b0114000311808220a2c3000000208828122750000c040a5296000c0001044d80a0d09d806060103814160238500602088282c647002d406020501000c0001808145c2c00180003014a0220a04b00006027206808ce6
  | 6, 2, 4 => 0x15c06510104414c002b80c0411021218000348808220a0b30006003010440a0460000c04110506a5ac00210455c1a0209d8000346008220a0d3000ae0301045620460000ca2110506844c0001818fc1a020a98000332808220a0d300028190104414046004b006023602834c0001044082a13a9d800a21180822290d3000ae03010440a456
  | 6, 2, 5 => 0x4bc06020882808c002b80822041509d8000208828350213b000320301044140460006406020882874c0001ae404110d0e98000c01808d80a0d3000062301045561660000c04119701054c000000c04110290d400110d010542213b0000411052cc082760000c041a250a800c0001870040a0d12980000018081409002800a6110506808986
  | 6, 2, 6 => 0xc96110506844c001800c0411054c9800570188c041102b000060601158141a60000e62020882834c0001044140413ac180003058443404153000065101044145860000c043708811d4c000180a6011028118005701808220a17300000070302834045000c006021bb9034c0001844147b020898003001844141a11300007210882834226
  | 6, 2, 7 => 0x822042c0a84ec0001808220a0d4d180003010283533003000780301020141a60000dd2020881408c000184804110b011800031180822290b3000ae0325808220a60600c040e0505808e00018dc221a2e0898009401808220a0b3000065201044141a6000000602088148aa000000c04080506940003212b8340400300006da01044145c6
  | 6, 2, 8 => 0x6020881090a002b80c04041500180003088295804113000041105068ee2760000c0496088282cc0001044ac0a0d09d8000208868b82a13b000600301044145860000c052108828b0c0001044141a8489d800030d01054001130000602052cc080060000c041105024eec000180822560502580057018086e112e300004110506a0e276
  | 6, 2, 9 => 0xc04042c0a800c0001870040a021618003001ba4220a3130000602088680936600008220a0d09db2c000a14c220a0d0e98000208828350d13b00006021b844b85860000c22ed0501044c0001044141a9a89d800025f844140413b0000411050684e7960000c040a0200160c000192c0411051618000205058080013b000060268044742a6
  | 6, 2, 10 => 0xc04500882874c000c80c041102811800030882834044d3000600301045561660000c46020886c34c000180950110b0118003c47808220a0d3000060205068007760000c041a2e0a800c0001870040a0d171800001f80c0411052800000311808220550000c46023582834c000a070220a0d0118000301044143a9bb00006020506a0e006
  | 6, 2, 11 => 0x4ec06020882834c00031f8141a0209d800030882808f51130000611050588a2260015c06910104414c0001808221a024e9800030885808229cb001380301044141660015c6003010440ac000184414f4020898000311808221a15300c0c2301044141670000d22110506844c000188c0411054e1800030102834003cb000060208828343b6
  | 6, 2, 12 => 0xc05160506800c0001028080013a9d8009401844141a11300006020882a7e0460000c0411054f8b0c00018081416330018000308829461a11300006230134014cf60000d220208828b0c002b80c04119e8298000205068940013b0000e02088282c0460000e78020882834c004180c84110d0118000311808220a93b0000602338442c046
  | 6, 2, 13 => 0x6003010440aa000a11c04110506980057018092c11053000061c01028346060000c043708acc08c001e00c04110505980003118441416113001440301044e01a60000ca2020886854c002b80c0411830118000208828351d13b00006da01044082a60000c04110506952c000104414050209d8000208828344313b000ae9401808220a6
  | 6, 2, 14 => 0x8220a0d3784ec002b80c0411028e9800021b8442c0413b0000642010442cdc60000c04110d51454c00018081544020018009401808220a2c3000ae0301044154360000c0411a101054c002b80814040009d8003001808221b0d3000061102868082260015c06023182808c0001808220a025058014001808220a023000141a0200044276
  | 6, 2, 15 => 0xc040a0d47400c000a0300c0a0d0118000301258220a2c3000041105058c82760000c84020885894c002b80c04110551d80003010280a04003001400301044140460000e8c020882812c001800c04110d0a98000301484221a1530000602280440a0460000c460208828bac0001340220a1d09d8005701808220502300006020506808616
  | 6, 3, 0 => 0x15c06020882936c0001808141a6f00180003a5808220a0d300006021b858080060027006110506844c0001870041a020a98000301044141aa53000040a0d170002760015c06025404408c000102808580009d80003010441549023000070108828082260000c96020886854c00a400c041105069800570184414431130021803010440a046
  | 6, 3, 1 => 0xc220a0b0885cc00a700c041105069800000180822050228000003010440a3a50000c04a808810b0c000600c04370b01180003210442c04113000060205058c80060008c0411050684ec002b80c220a228898000301534220a023000ae9c01808220a6000ac0602088282cc000188c0411050258003001809a00a67b00006020882a98586
  | 6, 3, 2 => 0x602088287ca002b80c0411052ed8003c0a14c220a0d3000ae0301028cc00600000065108828c4a000184414452c089800020882834044eb0000411051887427600270060208828b0c00a780c041105069800030882834bb1130000611052e8082260000c141a3300044c001800c220a0b089800072b808220a02300006b9010442c046
  | 6, 3, 3 => 0xc040a3316000c0001808220a93811806060104414d20d380006510104414096000f0ae030104414c002b80c4611050898000348808221a153000ae0301044092660000c840208858b8c002b84414c6020898003c01844141a1130000e0208828085860000c46020506800c0001d400411050698000c05808141a02300c0c02088282c3a7
  | 6, 3, 4 => 0xfc06020882812c00018086e11028118000208828342e13b0501802088282c047000c006020882812c0001d4c4602088298003c01808220a2c3000062308828b02260000c040a67811d0c000608c0482050698001429844141602300006230104414ea60054806020882808c000180814621d00180003010283551003000a2020882834276
  | 6, 3, 5 => 0xf406020882834c00018086411028118004b01044141a13b00006b901044355760000ca2020506800c0001808220a0d559800036d0081404003000061105058082260000c220a0b0e844c004a00c04110d0a9800030104415552c30000411051ec082760000c220a0d55044c000c80c041105129800035c808221a253001ae03010e014046
  | 6, 3, 6 => 0xc041105012b4c000188c0411668a98005701808220a693000060208d640858600008220a0b09d4cc0001068082a0009d800a003808220a02300006110534834226005600602089c034c0c01808220a0b0e9c0003014c0220a04b0000623010442c2a60000c04960886854c00010dc221a2e09d8000301038220a32300006110533408226
  | 6, 3, 7 => 0x15c60030882844c002b80c220a110b980003a300822d20d3000062301044155c600008220a0209eb6c000c80c220a020898005701808220a6a30000602051ec080060000dd2020882812c008180c0411028118003001808141a003000060208828081060000c043708858c8c005a80c4602088298000208829580413b000061105069a8226
  | 6, 3, 8 => 0xc220a2c0885cc000600c04370d1718003001808220a75300006020882886b060015c060208829b8c0001844141a6e08980003398082216023000060280844082a60a00c04110505874e000184414620257580057018082243153000285308828344a60000d5e02088282cc00019080411023a980057018cc0411053000064b0102834006
  | 6, 3, 9 => 0x15c060208b7854c0001809da0a020018000308828082253b001220208828342760015c06020891454c000184434de150898001901808220a2e3000062301220221a60000d720208868b8c00018443445150898000301578220a0d3001380301044342a60000c0411050244ec001800c220a2c0898000301029580400300006b90104408586
  | 6, 3, 10 => 0x6020886c34a00010467a0a0d09d8000001808220a17a80006020d19854006000c006020885854c002b80c0411051c1800000a070141a02280ec20207044140470001c04110d01054c0001808220a22ac1800020882808f513b0000411050588a276005800411050684ec000184414700d08980003012a0235f0230000411053d008276
  | 6, 3, 11 => 0x2500411050684ec0001a44040a0d00180003010dc221684b000060208828356260015c06021bb9008c002b80c220a020898005701844143a11300060b501808220a6000f006020886c34c0001809a0110541d800031bb9034041130006003010459a2a60011c0602088282cc000197c0411050698001401808100a0d3001ae030104414436
  | 6, 3, 12 => 0x8c0411050584ec000104414c6022c1800024b044141a13b000285308828345c600044141a1109d4cc002b80c4602088a98005701808220a1db000060205011ea0060000dee020882812c0001808141622801800142984414042c3000780301044342a60001c06060506808c000188c221a150898000311808220a59b0000602053d008006
  | 6, 3, 13 => 0x60208d8c082a60000c053d0506800c000188c0411052c1800030882808581130000611050e8b0226
  | 7, 0, 0 => 0x60208828b85860000c841105068082270a0300602088283404800000060208b34082a60000c041105010b16670000eca0208828340470000c0437050680800700000060208858082a600050ae03010441404700030060208828345c700050061105068082270015c06020882ac80470000c04110506808797000300602088280858700000ae0301044145c60000c220ab206808227
  | 7, 0, 1 => 0xc228205068082270000c220a72068082270000c04d00882834bb700050060208828345c70003006020882834aa7005600602088283404700050060208828085870000d72020882834047000000602088294a5860015c0602088299e047000c00602089f8141a70015c06420104414047000c0060208828342270000c220a0d33c08227000016a0301044140460003006021b82834047
  | 7, 0, 2 => 0xc0062301044141a70000c041141028085870000dd202680441404700008220a570680827700008236805068082770000dd202088283445700000060208868942a60015c06020882808b070000000030104414095000000602089b0141a600000060244044340460000c840208828345c70000c0c0208868082a70015c060208829c80470000c840208828085870000c040a0d01001677
  | 7, 0, 3 => 0xc056805068080070000c04110d010540070000c0411050688a2770000c380208828340470000c460298044141a70000006110d010542260035cae03010441404700000060208829660460000c04d0088282c0470000c041105068089370000c045308828343a700000064208ab83404600428060208828340470000c041105068742270000c040e088282c047002880602088282c047
  | 7, 0, 4 => 0xc040a0d010016970015c0602088e014047000000602088283477600000060208958141a600000060208868b82a60000ec2020882834047000000602088283507600000060208810b02a600030060208868082a70000006020882808b060000dd22301044141a700000041105058082760000e8c0208828340470000c460208828342a70000c040a570680800700000ae0301044082a6
  | 7, 0, 5 => 0xc0060298044141a70015c0602088280a04700000041105068942760015c060208828344370000c840208868082a70000c04d008828344a700018041105068082770000006025f8441404600050060208868082a70000006020882834796005a8060208828340470000c4602088283427700000060205058080060000c051808828340470000c4602088283416700288060208828344a7
  | 7, 0, 6 => 0xdee2301044141a70000c043708828350970015c060208828344570000c041141068082a70000da01105068082270020c060208828340470000006063f028340460000c0c02050680800700000060208c58141a6000c006e901044141a7000000411050104ea7600288ae030104414047000c0060208828342a70000c040a0d318080070000c050108828340470028806110506808227
  | 7, 0, 7 => 0xc04d008828345c70000c04110506808a47000000602088280a04600030041105068082770000c04d0088280858700000060b088283404600000ae02088280827600008220a0d01000277000c00602088283416700288060208828345c700000220a0d010442760000006020506894006002880602088280858700030060601028340470015c060268044140470000c8402088682c047
  | 7, 0, 8 => 0x500411050680827700030060205068080070000c22ab050680822700000060268044143a60000006020882834de60000006021b8442c0460000dd20208828340470000dd20208828343a700008220ab20680827700000ae03010280800600000041105068b827600000060a0d010002260015c062301044141a700000041105010b0276005ac0602088283404700000060208828351d6
  | 7, 0, 9 => 0x62301044141a600050060205068080070000c04113f0282c0470000c040ab2068080070000c041105068742770000c0411050580822700000060205068b80060000c220a148680822700008220a0d33c08277001080411050680827700000060205010b00060000c04110d010556c70000c460208828345870015c060208828c4047000000602088282c6460015c060208aac14047
  | 7, 0, 10 => 0xc4602088282c047000c0060208828345870000dee0208828340470000ec202088282c04700430600301044141a70000c056e088283404700288060208868082a70015c600301044141a700000060208828c43a60000c840205068080070000c04370882834457000640602088283404700008220a7206808277000f0062301044141a70000c056d08828340470000c0453088282c047
  | 7, 0, 11 => 0xf0600301044141a70000c057108828340470000c0570088283404700000060208828f604600000600301044141a600000060290844141a60000c04110506808ce70000004110d010542760000c460208829a41a70000c045308828344a70000c46021b844141a70000c220a0d010456f70000c04d008868082a70000c0411050689422700000065101044141a60000006da0104414046
  | 7, 0, 12 => 0xc84021b84434047000c00602088282c0470000c04113f0280858700000060208bb4140460000c041105010b02270000c0c0208828350d700000060208829580460000006020d01054006004300602088283404700000061c01028340460015c0602089f8140470015c060208828082270000006021b844345c600000064b01044141a60015c060208828340470015c060208828343a7
  | 7, 0, 13 => 0xc041105010b17270000006020882808f56000000602088282c4560000c041105068095d700000060208829e804600000069101044141a60015c062301044140470000c0530088282c047000f0060208828340470000c4611050680822700288041105068082770000c040a0d01000e070000c045308828345c7000c006021b844141a70000c045308828085870000c041105068b8227
  | 7, 0, 14 => 0xc043708828343a70000c04d005068080070000c04110505808277000c0060277844141a700001280301044141a600000060208829461a60000c220a0d0104573700288060205068080070000c4602088280858700000060208cf4141a60000c84020882966047003f80602088283404700009a01105068082770000c460208da0141a70015c060208814340470000dd202088282c047
  | 7, 0, 15 => 0x822ab05068082770015c600301044140470000dd20208828344a7000c006110506808227000640602088282c047000000602088143404600000040a0d010002760000c220a0d010457470000c0488088283404700000062301044141660000c0c0208828344570000006024b044141a60000006120882834046000c0060208828e01a70000c043708828340470000c46020882834097
  | 7, 1, 0 => 0x15c060298044140470000c220a0d010542270000c0c2301044141a7000c0060208828085870000e601105068082270000c04113f068082a700000060280844140460000c04110d0105422700000ae030104414436000c00602088295c1a700000060254044340460040c06020882834047000c0060208da0141a70000c46020882834c67018180411050682c04800008220a0d18808277
  | 7, 1, 1 => 0x600301044141660000c053008828085870003006020882834457000000e0208828340460000eea020882834047000000642010442c0460015c06e9010441404700000ae0301044144560000c040a0d188080070000c04ab05068080070000dd21105068082270000c041105068942770015c060208828082a7000000611050688a22600001380301044141a60000c045308868082a7
  | 7, 1, 2 => 0xae02088298c04600000780301044141a600000062308828342260600c0411050682c0480000c460208868082a70000dd20208828345c70000c220a0d010442770015c0602088282c0470000dd2020882808587000000602088288a5860000c220a0d058082270028806021b844340470000c040a1486808007000000602088297404600000060205068cc0060000c046b0882834047
  | 7, 1, 3 => 0xc0437088297404700288060208828350270a00c0411050682c04800000062301044145860000c041105068b82770000d5e0208828340470000c0c0208828f6047005d806020882834047000c0060601044141a70000c840208828344570000c041105010b027700030062301044141a700000ae0311808220a600050060208828344570000c460208828340070005006060882834047
  | 7, 1, 4 => 0xc46020882834cf70000c842301044141a70000006020882834d46004b0600301044141a70000c1602088283404700000060208829a41a600008220a0d0104f78700008227e050680827700050062301044141a7000000602088299a0460015c060208828344a700008220a0d010442770000c46020882ac81a7000000602088282c046000000602088282c3a60000eee020882834047
  | 7, 1, 5 => 0xc460208829c81a70000e1c2301044141a70000c0453050680800700030600301044141a70000c0c0208828340470000c0c0208828343a70015c061105068082270000c040a0d0100022700000ae3001808220a6000c00602088283400700000600308828342260000c0411050680913700000320301044140460000006b9010443404600000061105068442e6000c0060208868082a7
  | 7, 1, 6 => 0x6020882808a760015c0602088280858700000060208869bc2a60000dd20208868082a70000c220a0d010b0227000000602088688a2a60008c0411050680827700430ae0301044140470000c0510088283404700000600301044145860000c041105010b13770000c0437088282c0470000c460208828120470000c460208a08141a70015c060228044140470000c053008868082a7
  | 7, 1, 7 => 0xc04110d01054277000c0064201044141a70000006021bb90340460000c4602050680800700000061105068082260000006110506874226004b00602088283404700050180208828340470000c0411050680898700050600301044141a700000285308828340460015c060208828345c7000500642088283404700000060208828e01a60000c04110d01054ad7000c006020882ac81a7
  | 7, 1, 8 => 0x28806020882834457000c004110506808277000014402088a4340460000e380208828340470032806020882834047000c0060208829c81a7000000602088280858600000060208828745860000c043708828344a7000000411050684ea66000300602088283404700030060208828343a700000062301044342a600000ae030104414046000c006020882834cf700000ae0301044143a6
  | 7, 1, 9 => 0xc468f01044141a7000c00602050680800700008220a0d0105427700000060208aac2c0460000c840208828340470000a601105068082770000c840208828343a70015c06021b844140470000c04d008828344570000c6e11050680822700000060208828340960000006e908828c4046000500602088283404700050060208828343a70000006020882834a560000006af01044141a6
  | 7, 1, 10 => 0xc04110506808b070000c040a0d0105400700008220a0d058082770040cae0301044140470015c060208868082a70000c043708828345c7000008e0301044141a60000e1c020882834047000000602088a42c0460000c04370882808587005e40602088283404700288062301044141a700000600301044342a600000ae03010440a046003a404110506808277000000411050688a276
  | 7, 1, 11 => 0x288064201044340470000c040a0d010002770035c0602088283404700008220a0d0104f7b70000dd2020882834ec70000c04bf08828340470000c040a0d05808007000000003010440a0450000e5602088283404700000060235828340460000c04110d010557a7000004602088283427600000062301044140960000dd2020506808007000000602050688a0060000c460268044141a7
  | 7, 1, 12 => 0xc0060268044141a7000000602680299e04600008220a0d0104ea7700000060208829a61a60000c460208aac141a70015c0602088295c047000000602088282c4a60015c060208da01404700288600301044141a70000c236805068082270000c041105068089270000006020882834556000000623010283400600000060208868082a60000c0c02088282c04700000060208868742a6
  | 7, 1, 13 => 0xc040a0d010017c7000300602088282c0470000c0c0208828344a70000c043708868082a7000f0280301044141a70015c041105068082770001c060208828340470000c04110505808007000000611050580822600000600208828342760000c460208828347770000c460208958141a70000c2402088283404700288060208829580470000c460208828521a7000c00602089b0141a7
  | 7, 1, 14 => 0xc0c11050680822700008220a0d0104f7d70000c04d008828340470000c04d008828343a70000c0437088682c047000c006020882834627000c0060208aac141a70000c04a808828340470015c06020506808007000000602088282c5c60000c220a0d3180822700008220a0d010b027700000600301028340060000c040e0882834047002880602088283404700288060208828343a7
  | 7, 1, 15 => 0xc0c0208828085870000c8402088282c04700000ae0301044144a60000c040a0d010b000700000061105068942260000c045308828344570000004110506808276000c00602088283507700000041105068742760000c220a0d010453970000c04110506808e8700000060208828120460000efc0208828340470015c06060104414047000500602088282c0470000c0411050688a227
  | 7, 2, 0 => 0x86e1105068082770000c84020882834dc700030ae03010441404700560600301044141a7000300611050680822700050060208828344a70015c0602088280800700000ae0308828082260000c220a0d010002270000c0411410282c0470000006020506808006000000602050687400600000060208828945860000c0c0208828345c7000c00602088283479700030060208828344a7
  | 7, 2, 1 => 0x61105068b82260000db402088283404700328ae0301044140470000c041105010b00070000c041105068087770000c840208828344a7000000602088283466600000061105010b022600000180241028340460000006020882808ea60000e8c2301044141a7
  | 8, 0, 0 => 0xc04110506874c0301044141a02161cae0301044141a023800600301044141a60000c46020882834c0301044141a0209dc060208828341602380dd20208828340470000c0411050688ac0301044141a020a9c060298044141a0238c0060208828340470188c04110506808e030114c220a0d011c0602089f8141a02380c04110506808227
  | 8, 0, 1 => 0xa00c04110506808e030104415640d011c000301044141a2e3000060208828085860600c04110506808e002b80c04110501180602088283404003800061105068082260000c04110506894c0303008220a0d011c06020882834c60238000602088282c04601808220a5706808e0301046d00a0d011c06021b844141a02380006020882834046
  | 8, 0, 2 => 0x1808220a1486808e0301044141a31011c060208aac141a0238000602050680800600008220a0d0104ec0301340220a0d011d440301044141a023800060208868082a60180822820506808e030104414e40d011c06020882834cf02380c84020882834047
  | 9, 0, 0 => 0x6020882834046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000ffffffff800000000e0007ce38e38c1ce672fff0000000000000ffff0000000000000000070fffffff00007f
  | 0, 1 => 0xffff0000700000000fffffc00003f0e0f800fff0000ffff80000ffff000000000fc00ff007fe0003f000e07000000001ce600
  | 0, 2 => 0xffff800000000e0007c00003f0e0f800fffffff0000000000000e0007c000ffff0000000000000ffff80000ffff1fff83
  | 0, 3 => 0x1ce600000000000007c0000000e0007c0000000ffff80000fc001c0072fc003f0e0f87cfff0000e0007c000ffff000000
  | 0, 4 => 0xffffffffffe38ffff1ce672fff0000fffffffc003f000e070e38ffff1ce672fff0000ffffff000000000007ce0003f000e070
  | 0, 5 => 0xfc003f000e07ce3800001ce672e380000000070000fc001c007ffff0000000070fff03ff00ff800000000000000000e38c1c0072
  | 0, 6 => 0xfc00ffffff000e0001ce67203f03f01f07830000000000000e38ffff00e0700000000fffffc0000000000070fffe38c1ce672
  | 0, 7 => 0xfff03f000e0701fffc0fff1f8ffffe38c1ce672fffffff1ce672e38ff8f1fe7f3e00038000e07000003f00000000000000e0f800
  | 0, 8 => 0xfff00001ce600e3803ff00e6701c71c73e3198d0000000e0007ce38038000e070000ffffff007ffff000000007ffff03f000e000
  | 0, 9 => 0x3ffc0fe0f803fff03f000e07cfff03f000e07ce0003f000e070000ffff1ce60000000001ce600e00038000e07cfffffff1fff83
  | 0, 10 => 0xfff03f0e0f87c00000001ce6000000000e319801c7fc0fff1f8f000000000000000000001ce600e00ffff00e07000003f0000000
  | 0, 11 => 0xe3803f000e07000003ff00ff800000000000070000e0001c007200003f000e070fffffff00007fe38ffff1ce67203ffc0f1f0783
  | 0, 12 => 0xfffffff1ce67f000ffff1c007200000000000700000000e0f80000003f0000000fffffff00007f00000001ce600
  | 0, 13 => 0xe0007c000ffff0000700000000e0007c00000001ce6000000000ffff800000000e0f87ce0003f000e07000003f0000070
  | 0, 14 => 0x1c70000e3198d00003f000e00000003f000e0000000000e0007c000000000000000003f0000070e38e3fc1ce672000e0001c0072
  | 0, 15 => 0xffffe0007c0000000000000e00038000e070e0003f000e07000003f0e0f8000000000ffffff0001c73e3198de0003f000e070
  | 1, 0 => 0xfc0fff1f8ffff038000e070fff03ffff0000fff0000000070ffffc000000000000000000000ffffc0000ff80000000000007c
  | 1, 1 => 0xe3800000000000000000e0007c1ff0000ff1f8f000ffff1ce60000003f0000000e0003f000e070000ffff00007f000fc00ff007f
  | 1, 2 => 0xfc0fc0f1f0783e38e38c1ce67203ffc0fff1f83fffe0001c0072000ffff00007ffff000000007f000ffff1c0072e0003f000e070
  | 1, 3 => 0x3f000e070fff03ffe3ff80000fffffffffffff038000e0701c70070e0180cfff0000fffffffff03f00000700000000ffffff
  | 1, 4 => 0x3f0e0f87c000e38c1ce672e3fff8f1fe7f3fff000000ff80ff8e38c1ce672ffffc00ff007f0000000e0007cfff03f0e0f87c
  | 1, 5 => 0xe38e38c1ce672000fc00000000fff0000000000fc00000e0007cfc0fff0fff87fe3800001ce600fff00001ce672000fc00ff007f
  | 1, 6 => 0xe38e3ff1cfff20000000e00000ffffc0f1f0783fff00001ce60000003f0e0007cfffe38c1cfff2000fc0fff07ff000fc0f1f0783
  | 1, 7 => 0xfc003f0e0f87c000e0001c0072000038000e070fff0380e0e07ce0003801ce6700000000e0f87c000fc00ff007f0000000e0007c
  | 1, 8 => 0xe00038000e070fc00000000000fff0000e3198d000fc001f0783fffe38c1ce6720001fffe3ff8d000fc7fff1f8f000ffffe3198d
  | 1, 9 => 0xe0f800fff03ff000000fff03ffe0fffcfff00001ce672fff03ff00ff80ffffff0fff87f000fc0f1f00031c01c73e0180c
  | 1, 10 => 0xfff03f0fffffc03ffc001f0003e3800001ce6000001c00e3000de38e3fc1ce672000fc001c0072fff03f0e0f87ffc003f0fffffc
  | 1, 11 => 0xe380000000070fffe3ff1cfff2e3803801ce670000e38c1c0072fff0000e319fffc003f0e0f87c000ffff1ce6720000000e0007c
  | 1, 12 => 0xfc00e0007c03ffc0f1f0783000e0001c00720000000ff00001c70000e31980000e38c1ce600e38e38c1cfff2000fc0000007f
  | 1, 13 => 0xe38c00000003ffc0f1f0783fc003f0e0f87ce00e38c00e070000fc0fff007ffffffff1fff83fc0ffffe0f87c03ffc0f000003
  | 1, 14 => 0xe38fffffffff2e00e3801ce072000fc001f0003e000380e0e07cfffffff00e0701c00070e3198ce3fff8f1ce673fff03ffe0f87c
  | 1, 15 => 0xe000fff0000ff0000e38fc001c0072fc0ffff00e070000000000e00000000001c00000001c73e319800000000ff007c
  | 2, 0 => 0xfc0038000e070000e000fc007e000ffffe319ffe00038000e070fffffffe0f87ce38e0001c0072fc003f0e0f87cfff0000e31980
  | 2, 1 => 0xe0007cff8fffffcfe7e000e38c1ce600fffe3fcfcfe7ee38ffff1ce672fff03f0000000000e0001ce672e38ff8c1ce67f
  | 2, 2 => 0xe0003f01ce670e38e38c1ce6720000000e3198d00003f0e0007c00003ff00ff8000000001cff80038fc0f1c0602fc0fff0ffffff
  | 2, 3 => 0x1c71c00e3000dffffc001f00031c00070e0180c000fffffffffffc003801ce670fff03f0e0f87c1c0ffffe0180c00003f0ffff80
  | 2, 4 => 0xfc703f0e3f9fdfff03f000f800fff0000e3ff8dfffffff1ce600fffe3ff1ce672fff0070e0180ce38e38c1ce672e3fe38c1ce672
  | 2, 5 => 0xfff03f0e0f800fff03f0e0f87c0001c73e3000dfffe38cfffff2fc0fffffff87ffffe38c1ce67ffff1c00e3000de0003f0fffff0
  | 2, 6 => 0xfc0f000000fff03ff00ff80e38ffff1ce672e38ffff1ce67fff8e3fc1ce67efc00380e0e07c000ffffe3000de38e38cfffff2
  | 2, 7 => 0xfc003ffe0fffce38e38c1fe7f2e38ff8c1ce672ff8ffff1ce672fffe3fc1ce672fff03ff00ff800000000ff007fe0003f0e0e07c
  | 2, 8 => 0xe38e3801ce072e38ffffffe67fe38e3ff1ce672fff03f0e0f87ce38e38c00e070fc003f0e0fffc000fc0f1f0780fff0000e0f87c
  | 2, 9 => 0xfffffff1c0072fffff8c1ce6720000000e0007ce38ff8f1ce672000ffffe319801c71c73e3198dfff03f0e0fffcffffc001c0072
  | 2, 10 => 0xe0001c00720001c00e3198d00000001fe780fffe38c1ce672ff803f0e0f87cfff03f0e0007cfffe38c1ce672fc0e38c00e070
  | 2, 11 => 0xe0007c000fc001ce67203f00001f0783e0003f0e0f8700000000e0007c03ffc0f1f0783000fc00ff07fffffff8cffe67f
  | 2, 12 => 0xfc003f000007c03f0000000000000ffffff0000ff8e3fcfcfe7efc003ffe0f87ce3fe38c1fe7f3000ffffe0007c000ffff1ce672
  | 2, 13 => 0xfff0000000000ff8e3fcfffffefc00000ffff80000000000ff80fffffffffff80fff0000e0f800fff0000000000e38ff8cffe67f
  | 2, 14 => 0xfc0ffff000000ffffc00ffffff000ffffe0f8000000000ffff80fc00000e0f87c00000001f0780000fc00ffff80e38ff8cffffff
  | 2, 15 => 0xfc0fffffffffc000fc00ff007f000ffff0000000000000ffff8000003ff000000fffffffff007f000ffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffdb6fdbdfcbdb6ffffffffb4249b490f6207fe38e38c3ce672fff924a92954b924ffff494aa4249b490f6207fb6db6da00006f
  | 0, 1 => 0xb24ffff6d6af46d26db5fffffcdb6ffffffffb4fffdb6fffffdbdb6ffffdbdfa4249fc90ff207ff0027f064e8744924925ffff90
  | 0, 2 => 0xfffdb6fffffdb2402490e4207cdb6b7faf6fd34fffffffdbdfefb6db6daf6207fb6dffffdb4aef4924925ffff900004925094a80
  | 0, 3 => 0xdb6db6fffff90249b490b6207f249fc90ff207fdb6db6fffff90249fc90ff207ffc027f0e4f87cfffb6daf6b57ffffffffdbdfef
  | 0, 4 => 0x6db56d6ab4f7dffffffeeff492000024b510fc027f0e4f87cf3cffff7deef66db0000b6b55b249b49034207ff8027f0e4f874
  | 0, 5 => 0xf4027d024e07c618000034a452f3cb6da74a476249f4903c207ffffb2cab6b57bdb6036f00df80249900092004bb6df3cebe627b
  | 0, 6 => 0x6dbfdb5ffffff6dbf184bef77b91b27f0524d27fff924a92954bf3cffff7deef66dbfdb5ffffff208a080342072ffff3cebef77b
  | 0, 7 => 0xfffb7faf6fd7f0ffd80f9b178bffffbeffffffbfffffffffffffe38eb8d3de6f2e00238024e070924ffff494aa44920120f6fd10
  | 0, 8 => 0xfffd34ebef75bf3427ff64eef41c71c73c3198d6dbb490f6b57fe38a38834e472b6dffffff6aff2494925494acbfffb7faf6fd7f
  | 0, 9 => 0x4ad912ae4f813fffb7dab6f57ff7db7da34e47ff006ff56deaf4d34ffff7deeb441041043ce610e40279024e07cdb64b6f09df80
  | 0, 10 => 0xfffb7faf6fd7f41049257dee900820821c319800c348058b1389924924a000000d34d34e3ce610f24ffff6deaf4924b7fa404824
  | 0, 11 => 0xf3cb7fa74ec762499125924acb2002490642074208e0803c207200025b064683492426da000024fbefffffffff603fd80f1b0783
  | 0, 12 => 0x6db900092954bf7df7de3ce67fb6dffffff6aff20020802420704924925ffff9090027f0404824249249000006fc30c30c3ce610
  | 0, 13 => 0x249b490e4207fb2cffff7d6af62492490f6207f4924104bef7106dbd925ffffdb6dbb5b0f6fd7ff24b7fa64e874b2cb7fa746876
  | 0, 14 => 0xc30000821109d34b7fa74ec34d0027f064e834249fdb5ff6affb6d924a92004bb0027f0646874f3cf7fe7cee76249f080be207b
  | 0, 15 => 0xb6dffffff6aff0004925494a80e00279064e074f9227f0f6fd74d8027f0e4f834924924a2420100000c31410884f0027d024e074
  | 1, 0 => 0x4805090280fffb7daf6f57f9244a4aff2010fffb6daf6b57fffffedadb956f4920000929500492fc90499524240249024207c
  | 1, 1 => 0xf3c924a108442249b5b0f6687f0db000092150bdb6ffffffffb49006ff5494aa4e0027b064e87449224909295246dbfc90ffb57f
  | 1, 2 => 0xfc04a458992c8e38ebad7deef20bfd82fdb1f83ffff2cabeb57b0002490000024249000000004bb2cffff7d6af6f1027f074ec74
  | 1, 3 => 0x90027f0646834db60b6fc3df800002490242034fffb3cab6f57b1c71472c2190d249000024205bfffb7faf6fd7f0000000242010
  | 1, 4 => 0x25b064683400061842c6230e3ffb8f3fe7f34920000009500ff8e3ccbcf67affffedaffb57fb64b6dae4207cfffffffffffff
  | 1, 5 => 0xf3cf3ce3ce672000fc90490024db6024a009500fc026d0e4b07cfc9fff0fff87fe38c30c3ce6526db0000b6b55b249fdb5ff6aff
  | 1, 6 => 0xe38e3ad3ceef24920000f6b510fffda4f9b97cbfffdb6fffffdbb4027f0e4687cebae38c3cf772249fc95ff22ff0004805090280
  | 1, 7 => 0xfc06ff5edfafc00060802c20300002180246030fffb7daf6f57fe1063843ce6706c025b0e4f87cb6dfedaff207fb4026d0e4207c
  | 1, 8 => 0xf24b3ca24e070fc00240809048fff924a92954b01bd8051b0783fbee3ce3cf7720000d35414a840004c35490a84924ffff494aa4
  | 1, 9 => 0x4800120e4f810924024a000000ff627ffe4fffcfff924ab6b55b492012500df80ffffffafffd7f02dd80f1b02831c41c73c1188c
  | 1, 10 => 0xfffffffffffff03fd80a1b0503f3cdb6f7deed20411c10c3000df38e7fc7cee76208fc907d2076fc927f0e4f87ffd26ff5fffffc
  | 1, 11 => 0xe38a28834a472fbee3ef3cfff2e38e38c3ce672a28e38c3c62722cb000082114bfe4b7fae4f87c0006db56d6ab46c02490e4b07c
  | 1, 12 => 0x249fc90ff207f01b48051b0783b2cf2ca3c20720004800ff20101c71863c31989db6f3cebef730ebae3ad3cfff2249b49000006f
  | 1, 13 => 0x924f3ce08422002dd80f090283fc9b7f0f6f87fe20e38c2ce27026dfc9fff22ffdbfdb6f1bdf83fe4ffffedfafc02d900a000003
  | 1, 14 => 0xfbefffffffff6e08e3803ce072009d8001b0003e402790e4e07cfffffffffffff1c20c71c3198ce3df38e3ce673fe427fae4f87c
  | 1, 15 => 0x400010024e010fffda4affb55bf3cfeda7da476fe4ffffedfafc410010034e41000040003c20101861c73c31984249fc90ff207f
  | 2, 0 => 0xfc023c0a4f078249f490fe207f0002cb14108a4e20a38824e070fffffffffffffe38e2883ca472fd227f0f6fd7cfff9a6bd39dcb
  | 2, 1 => 0x6d22490f6b57cffcfffffdfefec30e38c3ce630ffff7fefeff7ff3cf7de3ce676fffb7fad2dd6f618e1843ce672e79f79c3ce67f
  | 2, 2 => 0xf106ff57deef4e79f38cbee67b0000000000000b6db7faf6687f0000125004a8049241253cff9003cd80f190682fdbfff5ffffff
  | 2, 3 => 0x1c71c52c3110dfffda4a9b954b1c00470c0180cffffffffffffffd263c4bef778fdb27f0f6fd7f9e4ffffc95aacd926ff5ffffb4
  | 2, 4 => 0xfc327f0e6f97ddb6036a00dd004d30000829509ffffffffffffff3ce3ce3ce672fff967ad29d4febae38cbef772e3ff38e3ee773
  | 2, 5 => 0xfffb7faf6fd7fff627fae4fd7c1451c73c3088dffffbeffffffbfedfffffffaffe79e38c3ce67bfff9e5ad3954ff926ff5fffff4
  | 2, 6 => 0x24d80f090280db6024a009500e38efbd7deef6e38e79c3ce676f78e7dc3ce67efc027d0e4f07c965ffffcb4aadebaebadfffff2
  | 2, 7 => 0xfc027f5e4fafce3aeb8d3fe7f2e38ff9c7de676ffcfffffdfefeffff7fefeff7f924036f004a802490000b6205bf4027f0e4e87c
  | 2, 8 => 0xe38e3883ce472f7dffffffeefff3ce3ef3ceef2fedb7fae4f87fe38e38c3ce672fd227f5e4fffc036d80f1b0780fffb7faf6fd7f
  | 2, 9 => 0xffffffffffffffffffdefff77f2406db5ed6afce3cfb8f3de6f29a6ffffcb5ba40c30c31c3198dfd227f0e4fd7cffffedaffb57f
  | 2, 10 => 0xa28e2883c20720c31c31c3198d41249053fe790efbe38cbef77bffcb7faf4fc7efffb7faf6fd7ff7df3ce3ce67bfe4f3ceacf278
  | 2, 11 => 0x24025b0e4687c618fdb57deef601b0000120503f8027f0e4f874000249064203403f900a12050325bfc95ff27fffffffdefff77f
  | 2, 12 => 0xb4026d000006c03f900a120503924ffffff6ab4ff8e7fcfcfe7efe427ffe4fafce3be38c3ee773b64ffffed6afc924ffff6d6ab4
  | 2, 13 => 0x6db000092954bffaeffdfffffefd24b65ffffd8492012500df80ffffffffffffffff936af6fd5bb6d924a00004be79ff9cffe67f
  | 2, 14 => 0xfe4ffffc9daecfffffffffffffda4ffffedfab44920000b6b5106c00000a4b05801248051b0780492fdb5ffffb4efbffbdffffff
  | 2, 15 => 0xff6fffffffffc0006c906d2034924b6da00002400049256d6a90924036f004a80fffffffffffff0006db5494aa4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 383 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 383 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 383 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 383 then wireAt i else 0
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
  | 4 => 15
  | 5 => 238
  | 6 => 1026
  | 7 => 529
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xed9cca53eba3e9c4c73fd04cc25e79c5b47ebdd9aee63f88a8b3bdec7d48d60b7c4e97e175e6bf474a99ba792bf806dc2a66346e0d042d33067835f8
  | 5, 0 => 0x441b8e2243554cdc434d08e1415041873f42ea3b3e9c90ce3e860a393e767d583da5a9eb3d6d64313d25a2a23b8c46933b83d3073ad9bf9e38787f75371aaba635fcf292356d3ef733a53584302af75d2f76efeb2e4065c82d7ee21a2c1600412b6d97f12a71fb75286c59f726984e5326629d212610de04255e2e0e23c3ce4c22e70e7e22ad24f52208b89721458a342043ce861fc0ee6b1e7262201c1e0f601bd4f3501b57572f18e5f03414aacf26140499ad137a9ce912b00c3111c4020c10dec6e00f8a85fa0f3d3b0c0eccb7a70e8c8ca50cc2e2050c3b5df10bcb57730ae5bca10a69f28d0934395605e49f020502b21504e1d45b044447fd02d59750
  | 5, 1 => 0x789e7dee789074cc77e279aa77d5c4f676f1469f76b5994376af045d767bbec775f7c6c275b35efb752f6ae874c5014a7423c9c27407aab773de712c7341d9d672d165627183152c713df6f470006e2e6e8b596f6e6f3a646d18060b6c33421b6b96901d6b568857681fab16650bd6e464fd8dcb64c3652b64b3ea056417dbcc639811c96198e9c8613d352660e2070c60dbe3ac600895e35ee31daa5edfb3d758e9dc56586ecfa25789947655d548d055440fcf550d4ed954b3c6a053bf531452c9a93951de37f750fde7cb4f940bc14eba172b4d50506e4cf3806f4bb8c7e64a8370304a5a35ce4a5888be48e57934470e438e46635c7745bcb0ae459bd3c2
  | 5, 2 => 0xc3b36811c3612ba0c1195d3ec05b9ae9bfb3db48bea1b47ebe1af7bebc1c79b1bbe3f362b27f064bb1a358cdb066e884b03d7c2dada5924aaa7d2622aa77d4dca94be1e6a92fc2dba6367e69a5b2626ea4f2ff8ea49065fba4445f8fa43399d6a41c1f8da33cd6cda322b74ba28b243ea1ba0f55a19df04aa1252f759fe2c6ce9f75e3029f4c4f5d9df552e79bfd59a89b302f2a9b1318a19ae7434c96d4e0ab9547c1b093be533993047db18e7fd6aa8e63d86f8d761add8c526fab8a5af8d28a452c6d889cdd8087bcedcd86b3dfff843a131f82e5797c82b7a6ee82a3963c803ce6ed7ee488637e0d91587d9e26c47c6e39e27b88feb67b3f7cad79ace3a8
  | 5, 3 => 0xfde4e3cbfbe03514fb8066c4fa380f46fa1d1aaef935f700f8db8035f83e2e08f66207e1f631abd6f3d718b8f324f9eef243b762f1d4071cf149ada4f0af2f90ed9c33bae9d11ce7e7a71e6fe72908c1e6f413c9e43f822de1b00eb3e16d3131df0e3457deb4858fdcb29136da358cacd8e52d5ed85dcff8d6e397a7d68a13d9d5c1388dd5301d34d4c6fceed3cc4582d2fb7215d031501cd0153111cdf66d2ecd104f4ecad65127c95391bac8fc2a80c4f257a6c3c560bf
  | 6, 0 => 0xdfd4e3c0dee402b0dc0c5d60db0d3410d8687440d5babb30cdf040e0ca4f57c0c76b2fc0c5be1980b7da8eb0ae66c630adc533a0aafd5740a9cf5a10a5a9dcf0a0a894309edd5850995e03309213d8508f4d4d408ee83a708c07176088b9c3708659755084d7e800843a94a07fdaf1307b51385078288e80740f978071ebcc60716f6f906fad7ee06d9735906cf925606b6b959066ef7a7066209e8063f5ebf062f755a06233fb405eabb9705a617bc0573298d0567fa510524aa2c04ee497a04721a46043b1bdf04252633041efcd403bc6c1002f9f53202d338cd0275ec3601925d2d01779c2001753c12013b890c013252b300ea61a6006237a80045c762
  | 6, 1 => 0x20e8a28b20d54d3220d3d93220ca8e69204bcc6a2045eef01faca7e11f8294af1f76f96f1f31b0021ea0a4c31e2327cd1d5b97f41d3b0f6a1d1ee7011d1577801c9cc1e11c4478291c28e05d1acafc521aaedd471a4fe545199b9aa81987414b191694321909f3b318a28870185e59bb185ae16017db655f17b900e117b4774e17802805176e56da176408fa16b942b41681cb891653145c161fa339160d76941606bed515e9c5231585a320155987f9154ed0c3153315f21487069a13b13c8e13812d7f1295c328124c5a831219a82e11066f1f10ea9867108d2ef010710fe51050454c10449474103477ae0efe74480e9a082d0e8e69950e8944d30e26c0ce
  | 6, 2 => 0x30955b10304644a52f89bd162f5de1ce2f27ccae2ec683ef2e64e4b72e51f46b2e3448982da9d6f92d2bd1232cfd4cb22cf7a5b62ccee7532cb1a93e2c6e01d62c076e612bdbac942b9976eb2b409edc2b3667192adcc1b82abba3112aa184d62a4073ab29cdbc9d298caa2529676491291223ad290561be2896304b2868c6752842b197283df56d27ded55727cd04cf27bf8f0327bc39d027524eb2274a42c5270d380a26ebfa1426cfdb0926c8b8692611ef1a2608ac4424f266bc243678862419746e23ea833723d0090123a8da9423a42b1a229e4def2274399d220e8aa621fbdc2d21f40ce021d7edd521d0e7b9215a0dca210d82f720fd6b5a20ee2271
  | 6, 3 => 0x453d38a84516d089449f109a449a9b48445fbd7243a5743a434798fc433fa33f429658684233ab98421efd3341d9382741420d97410447d340dbef8c3fd782c63fa021c53f8979b43f6a061b3f39563c3f313b653f11611b3ef14fff3ebf5c103e51fe3b3da2639c3d9d81a73cc1d84a3c6ac8df3bd217023b870fc23b345a953b125b123ad7d8023aa1aa6a3a842e223a4c49893a06291539efa32739e1a619393f11d338ff166438e2f75938d4e1af382d1e39381d549c3801359137dde00a37bf18f1379ef89d36948cac36252ae8355702dd3530b75c340c055d33d8291933c91f5733216aff32f45bef322057b6317c0015313c1e4c30fa978930b17a1b
  | 6, 4 => 0x55cefd0e55c348e95597600d557784d654d8e41854aaacd3547ca7b25467015e54552b865424883753ddd8b053caba2e53a4c05a538a35da52af5b3c51fc716d51b3213c518f293a513c925550fcb6f2507c18da5051ca7b503e8e905025bb244fce462c4fcce5404fb3e25c4f8329ef4ee86b794e59025a4e42782b4dd24aa94db991244d578b594d0678c84cf01bbb4cd1cab54c9daadc4c7d48184c68bc5b4c633dc34c551f784c450d694b08190f4ad4adef4ab096b74a4c602e499b621049153ad849134c5c490b118a47f6dbed4780bd4547692441471e576f46f8474e45eb8b7045d63c9845a5e83045894014458609ae4572338245701e224559780a
  | 6, 5 => 0x633d0b98631e225662fc9695627b547b6258019b623bc46b622c5a9961d2dd3a61c65e3561b6be2f61b265a160fb2cc96058ae2e60548533604f49696046d9e5603b2bc3601ccd3f5ff648c45fced2ec5fc4a3aa5f86c2bd5f71edf25f4a5e6d5f2fce295f16df6a5efafe985e8da9895e6b51f15e1189e65dfa1bfb5dee39365dd275755d6eca4c5d322de45cfc72835cb0e0f55c9ba2565c4e2ac45c32b0175be1ec575ad097475ac80da45aabee995a785beb5a7232805a2cc3f45a1ab87659ba99965953ddf2592638db58ee5f74589f948b58814a3c585b32aa57df6a9757c8899757856266577153eb56d50a2756a695485629f485561600d755db648e
  | 6, 6 => 0x75985b987574ca91752b753174fcc20174c9adb0740bdf8c73cb755b730ae2ca72d87a34725052357244448171c12ecf71bccea571a0c8457183ab2f715db15b7056d65b6fb5626e6f11f65b6f0cb6a46ebe83136e85e98a6e69ca7f6e52937b6df1755a6d96c7aa6d7bb37a6d7b13386d61d2f66d412eb66ca96ae46c6f73a86c5e9d666c475e656c195fe56acd02376aca05646a84c3626a5a9aa16a4ef36269fdfe6a69f194fb69aa60c369904ec969742fbe693c5b7b691dd65a68f8286568dcf4b568d576ef6830186d6811ca1f680024d067a1484c678355e2670fc65466c7c697662426086547369d6539ae4665381c05652df3b564ef0a7e63dad59c
  | 6, 7 => 0x858d83d5857c0d9e8577d8858575342884fccbd184937bae84702824844bb49683a89c88836fb0fb8341e6cc820143b281684513814c2608812906028115682e80e7474a80d5b09b80b991908041186a803f23d0802fba37801b2c61800a28127ff809647ff2edcb7f9d1abc7f5b88137f5292427f48b3307f3bfced7f2b106f7eb41dca7e5a3d027dffcae67d9e80da7cb55c377cacf5f97c01d0737bebb02d7bb3936c7b901b097b73fbfe7b62a7bf7acc2fde7a980be87a8d0b867a6b2f7f7a2269da79a44cd9799e547f78684e627858aa4078101b4377f3fc38775a52ed772dbff5772d50a876b925f8767b986376789125765f52287618c0097603a2dd
  | 6, 8 => 0x991e6b9a98d0b39298bbce8197b4d8af97b07d6e979e785397680ef196ff863395c3eedb95225003950fa574948d31c094852b0f94786b6d934f2dc492a6a201928c0e3292890d2d923b94a091fc868891f6280391d7069f919d2cb59157fd5a910b5043902d5b0c90113c018fc23b448fbe19f28f92ad8e8f468a9e8e4e62f08e26e5f78e0be2db8ce6acb38ccae75c8cb915e18ca614038c83f89b8c833b648c7fdf868c5c99298c0b847c8ba4c93a8b65ccd98b34a47b8b3305c98b02f4388af19b8f8ae6d52d89bb2ed6897d0b8e88d6051288b703e688ad1ada8890fbcf888eb4b3883db46387acf2eb86eeafff868e67f0866463d6863a3153863595e3
  | 6, 9 => 0xa6ff52c9a6cacdf5a63ffba9a5ae1eb4a59a5c9ea52e65f8a524a2aba502c4fda48a479aa473baa0a463c125a4333b0ba413b9c7a40c74cca3b7e119a3a94e3aa39dd200a389303ea37f1985a334fe9fa2c01375a292d4c7a28ac186a284981ba279624ba25a84c3a22d274ca1c1955da1bd63e5a19076c3a188fab4a16184dca1247672a074b5caa06ff038a065672ca02e19c39fc1c5e79f439daf9ef670569e464de59dc7736f9dc1a8b89da346aa9d96e8fd9d8dddf99d70937f9d132a089d0adbaf9c9854c09c2645f49bc3786c9ba4cf5f9ba41e079b9526e99b52b2589afff91c9af07c7b9aa8ebcf9a8b991c99c7e2709990e40999234a2d9920f1de
  | 6, 10 => 0xb4bd9204b4930443b4814cd8b464d06fb40a363cb371f52cb2a179deb2a00218b23cb867b201d8f2b1c9a275b1a7c4f6b1a2b464b1869559b16baef6b1627b89b0b62913b09b9061b09a0a08b0560419b03b1c5fb02a2632b01efd54afedb434af81c9c5aee36e06aedc9593aeb1faadaeaaf266ae809003ae6c4ac7ae111fefadf67b8eadac92cbad81abe0ad7a58c4ace12613acd99b96ac0f0adeabec456dabb88a4aab94a992ab90b049ab7d6cdfab380702ab2c5995ab28cf69aadb6b4aaabf4c3faa9b79a9aa939139aa57abf3aa4d43a7a9bb98f1a99d6bb8a8fc3611a8ca7341a89a1b07a866eacea8255610a810b083a7eb8b52a7741fd7a70aed3f
  | 6, 11 => 0xc0eb8503c0d37634c0c5fa01c08a1ed5c05d5205c025b034c02280dec01d00d3bff74d00bfd838e3bfc3819cbf92bc18bf7654e6bf30ed24bf131bf8bec23783beb26f60be97570abe857965be5fa350be50368bbe1587d9bd8092a1bd22ccf9bd15572dbcf93822bcf80b4bbcecec10bc9fcb20bc848ddbbc7596d4bc3d91cdbc1e4527bc12611abbf2accdbbf07120bb67b744bb339b09bae78f97baa52b5cba084093b9eb5792b9720104b9653685b949177ab91fed18b8b8e8a6b8852f28b884954fb8679c3bb7a3e183b749d50ab6fbc7a7b6f1867ab6b1f6ccb6af34c8b66b57ccb5b5d604b57d0e0db50f7633b502db71b4df7b92b4d20571b4c8bb29
  | 6, 12 => 0xd1793065d15b7c90d0f7e362d0ddca0fd0654eeacfd82b8bcfa211b3cf85f2a8cf7c0201cf57e870cf4432efcf0d9802ce889795ce12a4a5cda5fffdcda3dbeaccea5be6cc87f3f3cc7d1510cc45e7eecc0a1f19cc03e04ccbbf5154cb8faf96cb5b9707cb1fb958cad7f953ca011952c9dc4c4bc978dbe5c95e30c1c949a14ac93ab5fac8bad58ec8552445c7e502ffc7dce7d7c79fb992c7807e31c75463afc751eb93c7085763c6fa342cc6ddbaddc6737248c6062cb0c5c9e9aac5c9a184c5adca9fc5867703c5783282c572457ac55adcc7c4a34fb4c464d16cc369c7e8c2d474bfc2450d7fc1fd94bec1c565cdc1b2349ac19dc1f5c19cda02c18abb54
  | 6, 13 => 0xe0e275e3e0b6be53e03c95e6dfd42396dfd0b776dfbcf95bdf56b2f6defad26fdef4a904deea4cc4deb61762de3480bcde2d6931de236814dd9e38b0dcf1900adc67067bdc0fa01edc049fe3dbd8a66bdbc07111db389c42db2c04c2db0fe5b7db010e31daf02c62dad02734dac87343daaf4034da929287da3d7edcda0bbd3cd9fdeee2d9f06372d9bc2e31d9af9250d9302160d8fccb51d8ec8c0ad8d7a20ad897976bd847fa4bd83cb929d8078597d7ec2092d67cc18dd5cc2c4fd5a65f81d59af1ded5773a0dd4cbda4fd4b4b8a8d4965e36d487d60cd45296d2d449b624d43a869fd41e6794d3ca8f6fd32ec631d2bc36f4d23889ebd228ce82d19acd7e
  | 6, 14 => 0xf1a56a3df147f2cff11b7b9bf0ffaaaef02f611feffdf0edeff7e240ef8cabc4ef502352ef11659cef0000a9eebdc1fbee9658e8ee5ee79bee58be30ee2d6990ee12c54dee0d2566edf6a642ed7595abed236239ecfd23f0ecbf0b85ec41d777eb684c84eb5cccebeb24c538eb191113eb13a4a1eb03f5d0eaa1b528ea90c059ea63a1d8ea16f72fe9b06a39e9a3b529e965cbc5e936a7d3e9208258e90aad35e8f129c4e88255d3e71abdcee7069ed5e7001d28e6f82d98e6eb1180e64094aee5f3b30ee59a4bdce54ede62e53c002ae4d6fbb7e4939983e458c67ce44b61dae3f69acae3e26edde3d74a62e3b93d05e336bfaae2ba5319e2017376e1e260f1
  | 6, 15 => 0xffa2a6f3ff5c867ffee319e4febbdd1afe6faf54fe6ba077fe30dc64fd93ab53fd8f73a8fd76da79fd5abb6efcf71076fcd91e0cfccebbc2fcbcff01fc961bd4fc9291c7fc89bda6fc697111fc47648bfbada986fba0428cfb7093b6fad816effad792e2facfb439fa6b0999f9c8911ff904a915f8ade7b1f88e5610f8421c57f7f303bdf7c0730ef7751f32f75143c9f72e3071f7198568f7032598f6c82a8ef6b79cfbf6b5bc52f69a6c49f69a08d6f68924aaf664b761f65e2a99f62c6701f61649e1f5fa2ad6f5ece40cf5dd3d9ff5ad2c0ef5a7a612f5a51193f4ec0131f4864779f4226f40f40d7516f3f7bc57f353e2dff2f600f9f2aa2120f22e9b43
  | 6, 16 => 0xffcabaaeffbc9c1d
  | 7, 0 => 0x18bc18ae18b98c20189246be186b8f5c17c5189417c2485d17a485a0178866951772225816ed244d169873f5167ebc1d161ad833161a6e1f149e7b5a147387c814445611141f8fdd13ec0a33131d3b5412895f39122bc8a911f546a611c9fc5911417857108cbea2106602d21038dfc1101b3e7b0f88aeee0f52f7e70f1b3b410eccb7400e62c7b30e43a0310d31a8270d16e72c0c5bb0680c4e26000c11c00d0b8bbf6b0b5d6d290ae68dfb0ae213d90a5f088e0a5133e10a3f153309d73f8709c8d28f0801277907852a5a06a906ea0626d89105a02dba0564122f04e60c59041be4ce0402104d0346c6ec02fbbdeb02f5fddb0122554d00e84b5e002f4827
  | 7, 1 => 0x3b88345539a4d20d38d4e1af37c1649337b083fa37890e22376a4f69375c328c36c151b13661bf25358f846f35895b043578c84e3573656434d1c21a33513a60313507a630fa9789307681d72fd3ed912ee9e7722ee5f83b2e97aff22e10e0672db401b12cfda1512cf45da32ccf19132c5672462ba13a5c2b5379482aa950482955dcb1292e66d928f2496d28f185fd27ded557267c85392563fe1925029ba324f1d90e24c4815c242a74e0240e55d523bebf2123a42b1a2358f6eb2232fccd21da3c20212bd53220bd10b41dbf2e791c91f0b51c75d1aa1c59361b1c4478291a507ec01a28899f19e4b47719b15e681983ef5b19728323196926bf19570811
  | 7, 2 => 0x55ffc229557b785e54f6116554bb1162538ed0be537f76e65310cae8526f455b52652dd55164663951529dc450d632f750c1bb7d5036a9804f85907a4f2308104f1c75a54e31041e4e26b9014def43ed4d2f3c8a4d2885244cfebf194cd3f7294c50a0f34b8b4c2a4b550f714b36c4a049c137dd4969bbff48e4e5c048be36e948bd6fe847e56217479295b9475675db470ecdb246f3f1d646e757da46d9577146a9804d4633febd45d1eda144efaef644d38feb448b58424488eff644333198417604ab40fd5c89400015073f1911403e51fe3b3e22f7d83d7b1e3a3d084ce73cf2573b3cec2ddc3c5cd0913c05e1c63be83f2a3ba453603b9517d93b8c25f9
  | 7, 3 => 0x75a33707748bed8273eac0f873ba132f7128b4976f7c68896f1f7e7a6f0d25076e05b5cd6d08e2276c96dad26bf88c416bee9c076bbf6b7e6bb76e036aae48df6a7438dc69da458569904ec96986998d69742fbe694152886874221a67e36ec2679e3ab8673423ef6722ad00664a2e4d6640f86d6608c41364bb1a6864a8dd9c644d15206430b85d63ff7f4763d8096f62a89ff7628c80ec6285b16961b0ce8d617b8c5a61696dac603fd0126013f4556001d5a75fecffb25f8e85275eec2d245e4f53365e4e7aea5db7a25f5bfe6fce5bcd8fcd5ab5abb15a910ab55a24f22f59bf3e1359ba9996595bb8d458871ddb56713ef9563d6c9d563a3637560409b2
  | 7, 4 => 0x9825ead297e4107297941ecf975031b796f519d9967edfc8966e67f0964369b99595db79956af0e494ffe11f94dbd1b494acc952947f4d459437159c935864a692a935379244de839242763791ffdd0791c994b7919d2cb591869cbe911bcb61909436918ff96af68fdd4beb8f8b65ae8f6f46a38f0950aa8eebbd0c8c9dbddd8c97eb368c83f89b8b3625d88b33f1af8b3305c98ac1d328882473f28726336286fb3267868acfaf861a5c8185a3bc0f857f3777851f22be84d2c17584135e95834aeb7f831991368302b3d68130b34b80b18522804dee4d7f2d59fd7e31995e7dc3c7c37b7c8fb07b63897079ff8fe978ba6f2e76abcfae76a492f1764d3db5
  | 7, 5 => 0xbe620e8cbb5f66ffba47a138ba2b822db91fed18b8db3bf4b8b93da7b7f0e2c8b7eab95db7aa7e56b6e02c80b5e0fc76b5c668b8b523cd87b4800872b3034916b275c1e6b2383e46b19e29acb158ad0fb14a7c74b13c8e04b0316723afe37ca7af99e6ccaf359018af0a244eadf473f8ac584a90ab7128a0ab5d1858aa7319c3aa454a00a837e8f9a7eb8b52a77db8c7a6ea9da8a6bea662a6bb5e7fa5ef21d7a59a5c9ea50f6f2da42a80b8a3dc3944a3bebdf8a103dc80a0e18795a0c5688aa06d9774a022680c9fd23c049deb9d439de491ff9dd97e959ce2885c9c0a3ca09bea8a5f9bca85189b4c7f429b0e75849a7f96a99a31aaa699d4553f9839f57d
  | 7, 6 => 0xdc851221dc5b1b28dc497b37dc06615adb7c6105db27b5cbdae1e332dab6ff36da5e734eda067d68d982c8fbd916e5cfd8d84504d8387e39d80e38fad7fdd228d7c3a15ed71460e3d6a4388cd50030ebd358ca24d2b37aa2d111535ad0e21cd5d0bc3a17cf5bf13fce54a77fce16f6e3cdef810bcde6a237cdc8ba32cd52d7cdcb151971ca94fea2ca323fe6c9ad816cc90dcec6c87c4895c82a4e78c708d5a6c6ecb69bc692210fc68acfd0c66eb0c5c629c73fc5ca4838c54d108ec4cca2acc43bc065c437aadcc3827a75c3101f35c169a7a0c11b76cfc0a94172c09467eac08d2267c08ae272c088584abffa0036bff74d00bfb0bb14bf8bfaeebebd2cbb
  | 7, 7 => 0xf9554771f9392866f92dd199f911b28ef8ec2452f8da05a4f8a2ddc1f75ba0adf7278333f68b6510f601b9b0f542c7dcf46969daf43c55a5f3caa704f303c3f4f29bf981f27fda76f0a9d6b2f07125e4f071128bf05ab396efb5a3deefb3e998ef9984d3ef7f27d4eee8ad45eeca28f2ee9b0dd6edacebaced1e51c1eca0d884ec663512ec58a0dbec3c81d0ec01c0ebebf3dd49eaac3b0bea5d0618ea483678e9e3dfc4e8f3ed30e8ce564ce7baf5ffe7311744e6527f1ce5f93c5de45de151e4386609e3412cc1e2e2b38ee23775cde1f09bdde1edd638e0501feae010dfbadf890945df3cc41edf1b03fddee0cbf0de7c5035ddb2f137dd44ebefdccedae9
  | 7, 8 => 0xff731af6ff33d146ff047dfbfee73185fee14d72febb539efe971ab2fe7afba7fd1304b1fcf71076fcd4c3e5fbadfa39fba0a51cfaa3a2ccfa359d84fa34bf9efa02b812
  | 8, 0 => 0xc43bc0659437159c8302b3d64e31041e448b5842196926bf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x995110130100000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5, 0 => 0x30051101201000000000000000000000000000000000000000000000000030000048102000000000000000841020000000000000000000000000000000000048102000000000000000000030000000003000000000400000000030000000003000000000000000000040000000000000000000000000000000000000000000000000300000000000000000003000000000000000000000000000000
  | 5, 1 => 0x400000000000000000000000000000000000000000000000000000000000000000000000000000003000000000300000000000000084102000000000300000000040051101201000000000000254402010000084102000000000300000000000000000003000000000000000000000025440201000000000400000000000000000000000000000000511012010000000000
  | 5, 2 => 0x400000000000000000000000000000400000000000000000000000000000000000401050000004105000000000000000000040000004105000008410200511012010000000003000000000300000000000000000003000000000300000000000051101201000000000000000000000000000000000000000000000000000000000000000008410200000000030000048102
  | 5, 3 => 0x5110120100000000000051101201000000000000000841020000000004000000000000000000000000000000000000000400000841020000000000000000000000000000000000000004000000000000511012010000000004000000000200000000040000000003000000000000000000000000000003000000000000000841020000000000000000000400000000000000048102
  | 5, 4 => 0x511012010000000000000008410200000000030000000000005110120100000000000000000000005110120100000000000000000000000000000000000000030000000003000000000000000000040000000000000000000000000841020000000003000000000000000000000000000004000008410200000000040000000003000000000000000000000000000000000000000000511012010000000000
  | 5, 5 => 0x4000008410200000000000000004105000000000300000000040051101201000000000300000000000000000003000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000004000000000400511012010000000003000000000000000000000000000005000000000400000000000000000000
  | 5, 6 => 0x400000000000051101201000000000000000000000000000004000000000000000000000000000003000000000000000000000000000000000000000400000841020000004105000000000000000000030000000000000000000000000000000000000003000000000300000c0101000000000000000000000000000000005110120100000000030000000003000000000000000000040000084102
  | 5, 7 => 0x3000004010500000000000000000000000000000000000000000051101201000000000000000000030000000005005110120100000000000000000000
  | 6, 0 => 0x3000000000300000021010000101101000000000000000000050000000003000000000000000000010000000000000000000200000000030000000004000000e10100000000010000000004000000000000000000000000000000000000000000000000040000000002000000a101000000000300000000050000000002000000000200000000010000101101000000610100000000010000000004
  | 6, 1 => 0x4000000000000000000030000000003000000000400000000040000000003000000210100000000020000012101000000000000000000030000000003000000000100000000000000000001000000000000000000030000000003000000000000000000040000000003000000000500000000040000000000000000000000000000050000000000000004810200000000020000000000
  | 6, 2 => 0x50000101101000000000000000000000000000004000004010100000121010000000004000000e1010000000003000000000000000000000000000002000000000400000000030000000004000000a101000000610100000000000000000000000001210100000000040000000002000000000400000000010000000000000000000500000000040000000004000000000000000401010000000000
  | 6, 3 => 0x300000000030000000003000000000200000000050000000000000000000200000000000000000000000000a1010000000000000000000300000401010000002101000000000000000000010000040101000000000300000000030000000000000000000300000000030000000003000000a10100000000050000000000000000e101000000000000000000040000000002
  | 6, 4 => 0x30000000000000000000100000000000000000000000000000400000000000000000000000000000200000000050000000004000000000200000000000000000000000000000200000000040000000000000000000400000000040000000003000000000100000000000000000000000000000500000000030000000000000000000000000000000000000005000000000400000000040000000000
  | 6, 5 => 0x40000000002000000000300000000020000000005000000000000001011010000000001000000000500000481020000000000000000e1010000000003000000000000000000030000012101000000000000000841020000040105000008110100000c010100511012010000000003000000000000000000030000000004000000000300000061010000000000000000000200000121010000000003
  | 6, 6 => 0x21010000000004000000000100000000000000006101000000000000000c01010000040105000000000000000000000000000001000000410500000000020000000004000000000300000000000000000004000000000300000000020000000001000010110100000021010000000005000000e1010000084102000000000100000000040000000004000000000300000000010000000005
  | 6, 7 => 0x200000000030000040101000000000000000000030000000001000000000000000121010000000000000000000000000401010000085101000004010100000000040000000000000000000500000000000000000005000000000200000811010000000005000000000000000000030000000004000000000100000121010000000003000000000500000c0101000000000400000000000000000003
  | 6, 8 => 0x10000000000000000000400000000000000000000000000000200000000040000000003000000000300511012010000000003000000000400000000000000000003000008410200000000030000000003000000000100000000020000000005000000000000000000010000000004000000000500000000040000000000000000a10100000000020000000003000000000300000000020000000000
  | 6, 9 => 0x4000000e1010000000001000000000000000000030000000003000000000500000000020000000004000000000000000000030000000000000010110100000000030000000000000000000000000000020000006101000000000300000000000000000003000004010500000000050000000004000000000300000000000000000004000000000000000000040000040101
  | 6, 10 => 0x10000000004000000000100000000040000101101000000a10100000000000000000000000000a10100000000000000000003000000000300000000010000000002000000000200000000050000000001000010110100000000030000000003000000000200000000030000000001000000000300000061010000000000000000000100000000030000000003000000000400000000020000000000
  | 6, 11 => 0x3000000000300000000030000002101000000000400000000040000000003000000000100000000030000000003000000000300000000050000000005000000000000000000000000000004000000000400000000000000000000000000000300000000040000000003000000000000000000000000000000000000210100000851010000000002000000000400000000030000000003
  | 6, 12 => 0x40000000000000000000000000000000000000004000000000300000000030000000004000000000300000000020000000000000000000100000000010000000000000000000300000000020000000003000000000300000000050000000003000000000100000000000000000000000000000000000000000000000004000000000400000000000000048102000000000200000000030000000003
  | 6, 13 => 0x300000000010000000001000000e1010000085101000000000200000000000000000003000000a101000000000200000401050000000000000000000500000121010000000000000000000300000000000000000003000000000000000000040000000000000000000000000000000000040101000000000000000000050000040101000000000000000000030000040101000000000100000c0101
  | 6, 14 => 0x300000000030000000000000000000100000000040000000001000000e1010000006101000000000100000000000000000000000000000200000000010000000004005110120100000000030000000004000000a10100000000040000000005000000000200000000020000000000000000000000000000000000000000000010110100000000040000000004000004010500000000030000000005
  | 6, 15 => 0x101101000004010100000000040000000000000000e101000000000100001011010000000002000000000100000000040000000005000000000100000000020000000004000000000300000000020000101101000000000500000000040000000004000000000300000000020000000002005110120100000481020000000005000000000300000000040000000002000000610100000000030000000003
  | 6, 16 => 0x84102000000000300000000000000000002000000000000000000010000000003000008410200000000050000002101000000000200000000030000002101000000000100000000030000000004000000000300000000030000000004000000000500000000040000000005000000000400000000000000000003000000000400000000000000000003000010110100000000030000000000
  | 6, 17 => 0x30000000001000000000000000000030000000004000000000500000000040000000001000001210100000000030000000002000000000400000401050000000003000001210100000000030000085101000000000000000000020000000000000000000400000000030000000001000000000200000000010000000002000000000300000000000000000005000000000100000000040000000000
  | 6, 18 => 0xa10100000000030000000005000000e10100000000030000000002000000000100000000000000000003000000a10100000000020000000000000000000400001011010000000004000000000400000000000000000005000000e1010000000002000000000000000000020000000000000000a10100000000050000000000000000000200000000000000000003000000000300000000030000012101
  | 6, 19 => 0x50000000000000000000100000000030000000001000000000000000811010000000004000000000300000000020000000000000000000100000000010000000003000000000000000000000000000005000000000000000000000000002101000000000300000000030000000002000000000200000000030000000000000000000000000000030000000000000000000300000401050000000000
  | 6, 20 => 0xc01010000000003000000000400000481020000000000000000000500000000000000000000000004010100000000020000000000000004010100000000030051101201000000000200000000020000000003000000000100000000050000000003000000000200000000000000000005000000610100000000040000000003000000000200000061010000000000000000000100000000030000000002
  | 6, 21 => 0x300000000000000000004000000000100000000040000000003000001210100000000030000000003000000000100000000000000000002000010110100000000000000000003000000000400000000050000000004000000000400000000050000000004000000e10100000000030000000002000000000300000000030000000003000000e101000000000000000000050000000001
  | 6, 22 => 0x20000000000000000000100000000020000000003000000000300000000050000000004000000000400000000000000000005000000000200000000000000000001000000000300000000020000000000000000000500000841020000000003000004010100000000040000084102000000000400000000000000000001000001210100001011010000000002000000000000511012010000000002
  | 6, 23 => 0x3000000e10100000c010100000000020000000000000000610100000000020000000004000000000100000041050000000004000000000300000000000000000004000000000500000000030000004105000000000000000000000000101101000000000100000000000000000004000000000300000000050000000003000000e10100000401010000000002000004010100000000000000000003
  | 6, 24 => 0x10000000000000008410200000000020000000003000000000000000000050000000003000000000200000000040000000004000000000100000000000000000004000008410200000000000000000000000000000300000000030000000000000000000400000000040000000000000000000300000121010000000000000001210100000000030000000004000004010100000c01010000004105
  | 6, 25 => 0x1000000000400000000030000000004000000000000000000020000000000000000000400000000050000000000000010110100000000030000000003000000e10100000000000000084102000000000400000000000000000001000001210100000000020000000004000000000400000000010000000000000000a101000000a1010000000000000000000100000000030000000000
  | 6, 26 => 0x1210100000000000000000000000010110100000000000000000000000000000300000000020000000003000000e10100000000040000000000000004010100000000030000000003000000000100000000030000000000000000000000000021010000101101000000000000000000040000084102000000000000000061010000000003000000e1010000000004000000000400000000000000000003
  | 6, 27 => 0x50000000000000000000100000000010000000002000000000300000021010000000002000000000200000000050000000000000000000200000000010000000004000000000100000000000000000000000000000000000000000000000003000000000000000000030000000003000000000300000000000000000005000000000300000000040000000005000000000300000021010000000000
  | 6, 28 => 0x8110100000000030000000002005110120100000000000000000003000004010100000000000000000004000000000200000000050000081101000000000400000000040000000003000000000400000000010000000005000000000400000000000000000002000000000300000000050000000003000000000000000000010000000003000000000500000000020000000000000000a1010000000001
  | 6, 29 => 0x610100000000010000000003000000000300000000040000101101000000000300000000030000000002000000000400000000040000040101000000e10100000000020000000002000000000400000000020000000005000001210100000000030000000003000000000000000c0101000000000000000000030000000000000000000000000000000000000004000000210100000000000000000002
  | 6, 30 => 0x300000000000000000000000000000500000061010000000004000000000500000000020000000000000000000000000000000000000001000000000400000c0101000000000300000000000000000004000000a10100000000000000000000000000000000000c01010000002101000000000200000000030000000000000000000400000000040000000003000000000300000000040000000003
  | 6, 31 => 0x401010000000005000000000300000000000000000004000000000500000000000000000002000000000200000000040000000001000000000300000000030000000003000000000300000000020000000003000000000100000061010000000004000000000300000000030051101201000000000000000121010000000003000000000000000c0101000000000100000000020000000001
  | 6, 32 => 0xe1010000000001
  | 7, 0 => 0x1000000000300000000020000000003000000000200000000030000101101000000000100000000000000000000000000e101000000000100000000030000000001000000000200000000010000000001000000000300000121010000000005000000000300000000020000000004000000000400000000050000000004000000000200000000040000000001000000000200000000040000000003
  | 7, 1 => 0x30000012101000000000100000000050000000001000000000000000000050000000004000000000100000000000000000004000000000500000000050000000004000000000100000000050000000000000000000000000000010000000005000000000000000000020000002101000000000000000000010000000000000000000100000000030000000005000000a10100000000020000000002
  | 7, 2 => 0x30000000000000000000100000c010100000000010000000005000000000200000000020000000000000000000400000000010000000001000000000200000000010000000005000000000000000000050000000004000000a1010000000005000000000100000000010000040101000000000100000811010000000000000000000000000000030000000000000000000300000000010000000005
  | 7, 3 => 0x10000085101000000000100000000020000000003000000000000000000030000000005000000000500000000030000000001000000000400000000050000000001000000000100000000040000000000000000000100000000010000000001000000000500000061010000000000000000000100000000010000000003000000000300000000010000000004000000000300000000000000000001
  | 7, 4 => 0x4000000000200000000010000000003000000000000000000000000000002000000000200000000040000000000000000000300000000030000000001000000000300000000020000000001000000000200000000050000000001000000000100000000030000000001000000000000000000000000000000000000000100000000020000000001000000000100000000050000000003
  | 7, 5 => 0x400000000010000000001000000000300000000040000000004000000000400000000020000000000000000000100000000040000000005000000a1010000000005000000000100000000030000000001000000000100000000000000000004000000000400000000000000000002000000000000000000000000000002000000000500000000030000000003000004010100000000030000012101
  | 7, 6 => 0x10000000005000000000000000000000000000003000000000300000000010000000005000010110100000000020000000005000000e10100000000050000000000000000000100000000020000000005000000000500000000030000101101000000000200000000010000000001000000000500000000020000000001000000000500000000050000000001000000000200000000030000000000
  | 7, 7 => 0x30000040101000000000100000000010000000000000000000500000000020000000000000000000200000000000000000004000000000400000000020000000003000000000300000000050000000005000000000000000000010000000005000000000100000000000000000003000000000100000000000000000004000000210100000000010000000000000000000400000000000000000002
  | 7, 8 => 0x1000000e1010000000001000000000100000000000000000002000000000000000000010000000003000000000400000000050000000001000000000100000000000000006101000000000300000000020000000001000000000300000000010000000000000000000100000401010000000005000000e101000000000000000000010000000000000000210100000000010000000001
  | 7, 9 => 0x50000000000000000000200000000010000000005000000000300000000040000101101000000000200000000030000000002000000e10100000000000000000003000000000100000000000000000003000000210100000000030000000005000000000200000000010000000005000000000500000121010000000005000000000000000000010000000001000000000100000000020000101101
  | 7, 10 => 0x1000000000300000000010000000003000000000500000000000000000001000000a101000000000100000000030000000004000000000100000000010000000003000000000200000000030000000001000000000400000000010000012101000000000400000000020000000000000000000000000021010000000004000000000400000000010000000000000000000300000000010000000003
  | 7, 11 => 0x40000000004000000000100000000010000000001000000610100000000040000000002000000000200000000050000000002000000000000000000030000000001000000000300000401010000000003000000000300000000000000000004000000000400000000040000000005000000000100000000000000006101000000000400000000030000000002000000000300000000020000000001
  | 7, 12 => 0x10110100000000050000000003000000e1010000012101000000000200000000040000000002000000000400000000010000000004000000000400000000030000000004000000000200000000040000000001000004010100000000050000000002000000000100000061010000000003000000000500000000030000000001000000000200000000000000000001000000000200000000000000000001
  | 7, 13 => 0x30000101101000000000400000000030000000000000000e101000000a10100000000020000000001000000000400000000010000000005000000000300000000010000000004000000000000000000050000000005000000000500000000000000012101000000a101000000000300000021010000000001000000000000000000030000000000000000000100000000050000000000
  | 7, 14 => 0x40000000001000000000100000000040000000004000000000500000000010000000003000000000100000000020000000001000000000000000000020000000001000000000100000000000000000003000000000200000000010000000001000000210100000000000000000001000000000400000000000000000003000000000100000000020000000005000000000000000000000000000004
  | 7, 15 => 0x500000000030000000000000000000000000000010000000005000000000100000000010000000005000000000000000000050000000000000000a1010000040101000000000000000000030000000001000000000100000000030000000003000000000200000000020000000001000000000400000000010000000002000000000200000000040000000003000000610100000000010000000003
  | 7, 16 => 0x10000000005000000000300000000040000006101000000000100000000020000000000000000000300000000010000000004000000000300000000050000000000000000000000000000020000000001
  | 8, 0 => 0x100000000010000000001000000000100000000010000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 4 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 25 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 25 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_272 : ∀ i, 272 ≤ i → i < 273 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 272 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 273 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272)))))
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
private theorem z6_976 : ∀ i, 976 ≤ i → i < 981 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 976 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 981 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480))))) (range_split (range_split (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592))) (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720)))) (range_split (range_split (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848))) (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 z6_976))))))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 539 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 539 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18446744009280880640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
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
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_111070__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_111070__k11_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282365732439258959864014576015114240 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def f0 (x : Fin 7 → Bool) : Bool := (340282365732439258959864014576015114240 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18446744009280880640 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 9) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_111070__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_111070__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 7 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 9
    ⟨fun i => (15 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (15 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_111070__k11_aux
theorem PEqualNP.Outside.V_meta_111070__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732439258959864014576015114240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732439258959864014576015114240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_111070__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_111070__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
