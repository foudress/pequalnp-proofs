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

namespace PEqualNP.Outside.V_meta_109524__k11_aux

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

end PEqualNP.Outside.V_meta_109524__k11_aux

namespace PEqualNP.Outside.V_meta_109524__k11_aux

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

end PEqualNP.Outside.V_meta_109524__k11_aux

namespace PEqualNP.Outside.V_meta_109524__k11_aux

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

end PEqualNP.Outside.V_meta_109524__k11_aux

namespace PEqualNP.Outside.V_meta_109524__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_109524__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_109524__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_109524__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_109524__k11_aux.BaseMask_aux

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

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe0e0808000000000e0e0808000000000e0e0808000000000e0e0808000000000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffc00000c0000000ffc00000c0000000ffc00000c0000000ffc00000c0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffe08080c0000000ffe08080c0000000ffe08080c0000000ffe08080c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_55
def pairsG : List (Nat × Nat) := [(7, 39), (21, 53), (22, 54), (23, 55), (35, 39), (37, 39), (37, 53), (38, 39), (38, 54), (49, 53), (50, 54), (51, 55), (52, 53), (52, 54)]
def r1sG : List Nat := [7, 21, 22, 23, 35, 37, 37, 38, 38, 49, 50, 51, 52, 52]
def r2sG : List Nat := [39, 53, 54, 55, 39, 39, 53, 39, 54, 53, 54, 55, 53, 54]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [41941231613223]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe1109710
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000f000f000f000f0ff000000ff0000f000f000000000cc00cc00cc00ccaa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc31eff83b1e03674a7b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffd3bfffb6f5afb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(14, 30), (22, 30), (22, 54), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (38, 54), (40, 56), (42, 58), (44, 60), (46, 62), (48, 56), (50, 54), (50, 58), (52, 54), (52, 60)]
def r1sG : List Nat := [14, 22, 22, 24, 26, 26, 28, 28, 38, 40, 42, 44, 46, 48, 50, 50, 52, 52]
def r2sG : List Nat := [30, 30, 54, 56, 30, 58, 30, 60, 54, 56, 58, 60, 62, 56, 54, 58, 54, 60]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [55087623183928]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6c827880
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28282828282828284444444444444444aaaaaaaa000000015554000155540002a802a802a802a804040404040404040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc671cd537ffc03e0fe07be41107
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd675dd577ffeb3ffffafbed5157
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 39), (14, 30), (15, 31), (15, 47), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (35, 39), (37, 39), (37, 53), (38, 39), (38, 54), (40, 56), (41, 57), (42, 58), (43, 47), (43, 59), (44, 60), (45, 47), (45, 61), (46, 47), (46, 62), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [7, 14, 15, 15, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 35, 37, 37, 38, 38, 40, 41, 42, 43, 43, 44, 45, 45, 46, 46, 48, 49, 49, 50, 50, 51, 51, 52, 52, 52]
def r2sG : List Nat := [39, 30, 31, 47, 53, 30, 54, 31, 55, 56, 57, 30, 58, 31, 59, 30, 60, 31, 61, 39, 39, 53, 39, 54, 56, 57, 58, 47, 59, 60, 47, 61, 47, 62, 56, 53, 57, 54, 58, 55, 59, 53, 54, 60]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [57368653473589, 56191446556216, 31985497421854, 31951019784222, 28682650986270, 50771684373799, 56174332229686, 57368652494901, 28785125564216, 56191446490680, 50676573347382, 29786457389086, 47343881297447, 49542936279079, 25354051074078, 47395218857528, 49602832047672, 47343879534887]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 11
  | 5 => 428
  | 6 => 1439
  | 7 => 815
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4d728965
  | 4, 0 => 0xecdae92ed4f975a8a1436c548b2cae2b89cde3d8863fba6d7f8d7e2a6d9572b65cb601ff41f297020751d68f
  | 5, 0 => 0x2425e12b2393bfa623346ccd227aa822223ed18e2081999f202215df20180e5e200ecd44200e17521ef5ddf31e8e61051e37ff441e1be1021e088a901dd65f851c0f25e91ba4ef6e18daccbb18bfb067183e7c4917bb193617995abc17900ecf1729469916ebb61e16954f291665934f161a2ae214c478a1144412d4143947c01281fb991240051a10c95451103af7b50f62506f0f035cf80ecd48730e9bf3390d4762a50d213aee0cd8b7280ca3b5de0c0a4d6b0ba135040b6b81390ad30aa50a8aaae10a3f37020a3c3f3c09da865d09d5b7da0830d45e0673944205b01a6804d532940351d1ce034976e802e354b502d056d102c31dfc007f0e430041c3b5
  | 5, 1 => 0x4e1f34154d9309cb4d25b1a44d0bc2944cbacb004bab91354b80002a4b44d3064a3e43f24a279e144773e7624702a7dc46f0f97146c82e914620119a457a83134505697443413f47419a98ea415425b440d71bd13d3683273cf59fa73ca7998939d64d1a38d3973d378beaea37866b73377d550c377c4b013747db913718a4e736b3ecc6355d1cd434c043b8347411ee33889fdc336772e8334a0c28334434cb331ab39432dec133329abcad323918a931c691ed31c06e6a3181c7a82d1d4c772b80ce712b7ee5f42b4a0d592b36b6e72afa8a482a45c3a929fdad662985c06f2948c44b28851e3328557a0a28298c5f27161fbe24f9b10424d3bdbe244a4781
  | 5, 2 => 0x73248fb973235df57292540271ed0d95714d45e770e8b19d7020f12b6ff391e16f5970966deb721c6b006ef06a0153b269a7b6a6698f2018693bef4d68507d3b683ce45d681d6c9767eade096607e9a265efa62764f4862264d39cab64947283646e780263e0a3c862be5a75626f45d2620fd13e6058f2a05fb2627c5f9dcd7b5f821a665ec6f06a5e9adde95dedf50b5d9c84f75d994d135d7966b85bafa1ca5a84dd5b5a673b9e59df37c55854cdfe57a5705456a836a9569759555553349e54404f9853dce95e53b7ebcd539454e6538384be531087ab5284362551f2f5115198c41351724e25516db7555159a88e515210cf51360f9c5102fd294fadc837
  | 5, 3 => 0x9ac9f35e9aaf92109a7026c599d8c63799bd0b2a991ebe65991973c698a8812798801179979364a897318d62969d17a095e0eebd95dcaa0295833307948480a39420fe5d93c3187492089c5491c655dd915b2dac8fb2f7bc8f561abc8f4176b68f1ef4568ed0f6c48eaafb138e27618f8d8165b98c6baca88bb881318a9255548981eb7c8939cb3188a4c6bd87cbed6c871d2eb886a8cbe9863594b485b9c8b8853528a3848c1f4084228a218324316e8283764c81f0c7ff808516a78052bc108040d98e7feb89ed7f1b39ec7e90f5b37e8a54da7e0006ba7ddfc3857d2b8e067ac65536794c4611793eb5f3793ddc9778fc716d783ce013775cf52a768d711f
  | 5, 4 => 0xc2368b15c20f2a6dc1526e7fc0b679a5c05a97b4bf0d5022becd1b04bdccd7cebca7a943bbb91671bb54bfbdba346190b9cf5d4fb95c603cb87c1d4bb85aaf32b7bcb1ffb69df171b583c351b45120b9b434601db40727f4b3522183b12f3e85b08748f5b023f8bcb019babeb0015c78af4c4a15af4200cbae568eb9ad6be8bdacac9d23ac485ee6ac1ed6ecab23472daa192b4ba9d06271a9c50c95a95844b9a7a02e9ba722f462a706f28ea6fe57eda5dfe605a571be00a5402875a495c468a46ad624a461bceaa3d7e99ea35383b1a311fe07a30c0bd1a2ff1743a2f5cc65a13d07e49f7ac0ad9e8c9e819c5dc4679bff231b9b9e35d89b86d5649b4c3c05
  | 5, 5 => 0xe2f1cbf8e2a9f0b1e26a664ae22d262ae16fda57e0a520e0e0405378dff7dff7df3d8995df2d496ddeb811dddeae92a5dda8cdbbdce84308dc24ece0dc21711bdb34587eda0805d4d9720772d8f0734ad8c44284d8a19c4cd7c182b5d66cc9bcd650861fd500da7fd4ce6d2fd4aeb57cd41be88bd313061ad2b7c76bd2634ec7d1cfc499d08a4dc7d0340b71d017f886d0141964ceaad83bccf85c3accc6f94ecc577924cc3ba632cba49ca0cb0d39e1ca658e24c95415a4c915c72ec8373744c7b8fd94c7808925c6fd89a6c6ccaa0dc69e1f3cc699a5bcc6965783c68a8c93c5216820c4f4d7a6c4e6b67ac40612dec39c08ddc356d579c2f4eaa7c2f2f18f
  | 5, 6 => 0xfff86659ff666e86ff475d1efd5c7e8afd110aabfba27225fb94876cfb1206b5fafbee4ffa7b49cdfa6af001f9c92c2cf9649c18f8fda793f8556f18f7a7063df68b21d3f6695488f521fd60f2ff4a3ff2f32c7cf2926d72f20afa9bf1f11e72f03a2b57f017791eefc3e66eefa70195ee379da1ed43faaaed06a6d7ec385d94ebec3ff6eb4ceb82ead6fa12ea147196e9c683a6e9c571c2e5bd4b47e4dcce44e3c1f638e3ba6dd9e39af613e2fe76c6
  | 6, 0 => 0xa0ee3b50a0aa76c09edd585097f4255090ca4c609013c7908f4d4d408e5298e08c0717608a714d3088b9c370846175408302b810816162107fe25ca07eef283078288e8077e2f710756736a073fa10a071ebcc6070b6e270700674a06e984f906d9735906b6b95906a21a9606974e470662aadd0644ced0063f5ebf063e36ac061ec7a905ecc2ee05a60b080573298d0567fa5104d6122404d5329404cce9630462e135043b1bdf0434951c03e84179034976e803413e1502d338cd02c7e6d102be7c8f023e59480207ae47019e8ae901992da4019467fd0176ad7b01766d8100f8abef00ea61a6004dba2d00467d540045c762001ac4880012918d0010041b
  | 6, 1 => 0x14c5e0891487069a146dd678145b541c13df56a013c04fec138fa7f912e6d71512d1616712b7be2112a2c4111287de6912865704126312631231effa11ea99d71182c6e911154bd01102cabf10e52e3610c4d054108f73d2108dfb0010886d16104494741017b4b80ff03ee00feca8e60fc8eb900f856abc0f764fbf0f47b66e0f39231c0f164bd20ea9e7200ea563de0e26c0ce0dc576640dc4a8b00db727de0db0d3410d9ccffb0d7be6840ce919930cd8b7280cce62560ca4f57c0c908a7a0c86d19d0c76b2fc0c74b7400c5be1980c5483450c3154750b8dbacc0b1419d90b0530bd0aafd5740a8238c00a5a9dcf0a51fbae0a4b7ec00a3edfed0a25bb57
  | 6, 2 => 0x2109b4d620e529ec20d3d93220a75a5120179d6d1fc7531a1f8294af1f511eb71f4a28031ea7e76f1e835aa61e8136e51e135a8d1dfc4fb01de8a87b1da9ff4c1da40df11d815c911d65b5511d36d8aa1d1ee7011cef07261cca10ce1cb356241c9cc1e11c879ee11c0fe3d51bede05a1bcba7ce1bb968751b7d79d91b7721b91b59c8011b30be7f1ae554351acafc521a81704b1a3d0b5f19f58fc019af0e961982af9c197635b718917f9418667dc9185ae1601807907d17d388ff17951258178f9dc81788ef501783d36c1780280517744cf81746a36f170095b5169bf897167b58e81675fec3165410291653145c155987f91504d43414f3930214e09a1e
  | 6, 3 => 0x2bcc7b472bc998c72bb186fd2baf016a2ba6b5582b8ad2742b7d99b12b6387552b5f9e7a2b4ac7fd2b36b6e72ae868082ad82ba32ac219502abba3112aa184d62a7a04d92a67b2802a4d8afd2a1cd322299b0d96298caa2529676491294cfc6729450b27291223ad2868c6752842b197281b2201280b706c27bf8f03279ce75e2791efa1278f668c2703085a26aab89b2616df2126112bb2260e4a012608ac4425eb7b9e25d3d7df25999f7324a13bdf246ee10624548923241a1c8a23fdbfd123ca24ee23c6143323a8da942393bfa62318ae5622e4e37422be162a2285da6421f40ce021d6d25821c7313121837db4217ea905215a0dca214225a9210d82f7
  | 6, 4 => 0x35ab71283582312935389f9734fe1ea634fa509a34c43a9434bd92e3346fa32d3461b8743459aef934173658340feda7340c055d33df37bd33cd00b333c91f573395cf30338dc01b3385f826334cda4d333c765833216aff32dfd22e32c3ca6c32a284ca32998b1f329818b03231cd20322057b63216e77831f89ca731e334c431d0742331bf5f2d313c1e4c3123d1e4310d147d310afcac3105ef0430f9412f30d6f4ba30743745305bb512304cf1e3303ddc3130343069301975582fcb4fee2fa06bf22f5852db2e9e1f372e66f2e72e3e0f752e3448982df2d40c2d7eac952d776fb92d5f599c2d4129642cfd4cb22cf7a5b62cce2c512c25485b2bede960
  | 6, 5 => 0x43cfd02243bdc42543b78a8843a1de0c4383eba24357dbe9434798fc433fa33f4309704442ed00d242a7b7654286ec44421efd3341e6b4da4197cdb1417ae7e740fb2d0a40ee716640d19f57408dc430407261223fed3e263fa021c53f768bf93f313b653f11611b3efea07a3e471fb43e3551b83e12c7723df392da3da2639c3d3209773cc603293cc5e1b93cc1d84a3cc117773c6ac8df3c5d338d3bcc4b8e3b7ce9693b1ea6523aece2273ae2a9193ad7d8023a8d85f33a7dbf433a4ffc3c3a3b06ec39d4ef2839a6d15b395f96ae394fcac6394c3f4b3914951438c9390938650d42371fff3136e6415536948cac3666b6bc3663445d364194093629af92
  | 6, 6 => 0x4ded216a4de1bf624d8440ef4d595cf34d4c66a74d2e5b284d0678c84cea2c554ce69ba94ccd68b54ca59ae14c8834214c7d48184c708b194c68bc5b4c51f1b64c4ad1124c450d694c3eeeff4bfbcd8a4bd0eb074b8ed0cc4b3060ba4b1bed884af290644ae5e9754ad4adef4ab096b74a4c602e4a1e474449fe0d9749aef55f499b524548c0a48248882d4b4872a694482f817747a37985479a797b4780bd4547610a6f475dee0846f8474e46de68bf46c1b2c8465d31f0464aa44845f7656045eb319d45d63c9845c4616d45a5e83045701e224559780a4555d85f4516d08944e3171544d77e73448e9c83448677754479c384445fbd724438b2414421a80f
  | 6, 7 => 0x5c32b0175bdf984a5b45a6f85ad8c0e35ac6b0145a85e4375a56ee1d59e1e4e4594ecaa75932abff5931249a58dbfe4c58c2049758bcfd23589b9a1a5896ffd458814a3c584e9a59580f57e757c8899757ad98555785626657498f285733c24d572c39ee56d50a2756a836a9569ffdd65697767c55cefd0e55b53677557784d654b718e254aaacd354a4b0e3547db453547ca7b2541f25c853ddd8b053caba2e53b9ba0953a4c05a538a35da5266c0a7524fe4c2524939f0521743d9520d5c2451a7fdc3518ce16f50fcb6f250c4936c50884a3e507c18da5051ca7b5010ae604fb8e3cd4f8a3cb44f8329ef4f5a6fd74ecd1a174eb232304e59025a4e3bb83d
  | 6, 8 => 0x67353b4c6724a555670fc65467050afc66cfa9b56663d99d65ebaf436539ae4664ef0a7e64be282364b96a3e648f1a2b644dff796434111b6383c832633d0b986335b283631f464862ef45bf62d8cb5d62d28e7962bab16b62b51302628562b1627b547b624689f46215f55361d2dd3a61c7aebf61b265a16175c9e86157bd3361524f3b6124672460c081b760b5c6bf60b20f5b60956ca760829233605add07603fdd45602f216a601ccd3f5fc4a3aa5fb2627c5fafeba65fae7b465f7c47355f71edf25f3c4a0f5f31b6b85f16df6a5ec6f06a5eb23f4b5e8300af5e656a0e5dfa1bfb5dc250ec5da62f275d9bc4b85d863dab5d1b453d5cea777a5c70547a
  | 6, 9 => 0x71fe05ed71faf6d871e7969571c71b6c71a0c8457192f5f77183ab2f715db15b715da114715349d87116393b706fc19e7056d65b70539c7b703bd3726ff442ca6ff14a9a6fbb61236f2dc9df6f11f65b6ef5db166ed9c95b6e85e98a6e7d846d6e61eeb26e52937b6dcb66586dc9b1f96da2f8dc6da24bfb6d7bb37a6d601cda6d5d4dc16d3049b76d0273236cc1acb76c6f73a86c55d0e46c195fe56c173d306bf1e3996ba2e3c56b7d7ea96b5c6a0b6b4274146addd2ff6aca05646a74f2846a5a9aa16a4ef8b06a4a0e886a41252269fdfe6a698d16a669627b62691f115e68d576ef689eda766821124f67b5e9b667a1484c6785dc5d678355e2676ecbc2
  | 6, 10 => 0x7d3ab3ae7d308eda7cac07e37c8d51b07c6b304c7c5a51ca7c4862047bdfce387ba061757b901b097b01ab087ad078527aa6eb6e7a98c0657a67c9f27a2be2bb7a1a3cad79eb1b2979e743ee79a9ddf479a44cd9798360047976ef16796b0d3e796125a8793f434279200ff079044e3e78c6f98a78c1b50e78c0425f78b944807891b1e4787f67e7787346327846c68b780f765b77ce9f7a77a831ff779a8f9a776db15b772d50a876eb3c5676e6da9276cbd07576bb42fd76043cb67603a2dd75a67d70758c4baf755c77a1754b623c74cc00e574391d8f73c3ec9873b1f09c73a5639773a0196773248fb973241c62730ae2ca72d87a34725c549372066a1f
  | 6, 11 => 0x897d0b8e895f19248931b9da88d6051288bd9263884bebd2883d2e4d87997d8387347efa8731d6b786eeafff868e67f085bc2eb185b1d12f85a96e1085960094858cd2d18577d885857534288519a7da85048bb884fccbd184c9baf484b611ad849fcae6849e60708498e7e78490d644846fe2a4844d31328430e6bc84224d3684075be383fd490b83db04768341e6cc82ff2eb582cc14a782a99cc182771924819b4b08817986fa817776b0815b94908129060280f5fc9980f382ad80e01cf380a2987a8052bc108041186a7f9e142e7f7faf457f3bfced7f1b39ec7edd58257edd4d4e7e6b005c7dd684707dd4c7e17dd29a7c7d76b7087d73adbe7d4c6e46
  | 6, 12 => 0x93f1ac00935f6e71934f2dc4933784ad93346ca692f9ae4292c559d792c42ceb9267aa0892157158920a199591d7069f9180cfe5917a56a591674873915e5498913440999129b3919121ff0690c116f7902d5b0c8fdbcb6e8f80f1fe8f6a7ab58f648a5d8f4be6f88f1ef4568f1938c68f1475508ef9c1008e8e3ec98e66fa928e4e62f08e26e5f78e19b6d98e0be2db8dc4f0078d7ea7078cfd17308ce6acb38ccae75c8cb996418c833b648c62b7b28c6185ee8c50b5c68c0b847c8bb881318b6e36028b5be9dd8b34a47b8b02f4388ac8737d8ac1d5438aa7bbf78a7a9db88a7a9a9d8a65f51b8a4f9bed8a3f7f2d8a2f0bc18a26d99689d75f6489a3748f
  | 6, 13 => 0xa10a1565a0fdb8f1a0c6eeada0af5378a074b5ca9fab6f3f9fa8567c9f67cab99f4d72d69f439daf9f18498f9efdaaf79efcd1079ef670569ed629319ea6c2f29e6c565d9e626cf09e2dbe589dd707849dca47399d69c5889d60b21a9d533dd29d44baad9cd00f1e9c8d6c9a9c72a3fe9c6e691e9c4db9bc9c18e74f9c029e899bff231b9be12bd29bce09ba9b9526e99b5bb1f19b52b2589b3ab74b9b27dcd09a8b991c99b6e7dd9990e409995be1e199428cac99179fc8986c3047984f4b6e9794217297680ef19708cd8896840947967933609669b5ff9635c4ff95ec448395bdb7e29582637995225003948c8109946f1f6a945f6d9c9419aea49404276e
  | 6, 14 => 0xabf1c0c1ab94a992ab90b049ab857edeab6b67d5ab42051eab05e902aae1ae72aadedeb1aad10d92aab9a7a6aa9955a5aa1ba8b3aa158286a9bb98f1a9aa7334a940276aa920a530a8fc3611a8cc5a0fa8ca7341a8c0c2e9a89a1b07a87daad0a868e3a2a85cec60a84c9b72a826a19ea8255610a8251c4ca7ebf9c1a7c38a13a76b4f4da750f76aa747bb54a70aed3fa6eaaadba6ce477ea6bbd83da6768364a655fa48a64dd2f5a62f3de2a5e53bfca5cc4276a54674b0a51eb3baa4a14780a406231da3c7f93da3b7e119a3a81984a37f1985a31a70daa30cf008a303ad69a2c01375a2a90c1ea279624ba246da7da22d274ca214b22aa1e82bd5a11dae43
  | 6, 15 => 0xb89bbd53b892642bb878f4a0b8378215b7beecdcb7a3f4dcb7a3e183b78d828eb763de43b75e26bbb749d50ab71ac2efb6632867b5a64868b5a0a8acb533f09fb530b720b4fd6111b4bd3b95b45120b9b4081b57b3ae4ebeb3a53584b369e4f5b334208fb332743ab312af53b2c920a9b2a179deb2a00218b23f27e3b1e4efa1b1a7c4f6b1627b89b13c9edfb0f417edb0d645dbb0af902bb09b9061b0502006b03b1c5fb033fd81b02a2632afedb434afe72ad6afd73875af81c9c5af6ec8cdaf5aa227af3e8a8faf1ad1fbaee36e06aeb1faadae7a07f8ae4f062dae129a99ad40cc1bad2c0b55aceef7fdacd99b96acb66c0bac967cd9ac3c988dac370a2e
  | 6, 16 => 0xc38116fec34137aac3248b03c2eec356c2d474bfc2aec2d5c23ae89fc206fc39c1fd94bec19cda02c17b45e8c1438dfbc0eb8503c0d361dbc0c5fa01c0c020cbc0aefa8cc060a091c03e5c87bfec80b1bfcadd86bfc27170bfb9dd08bfa11cd6bf131bf8bf0ddd28befa5640beb21e97be8bda16be86f9c0be857965be1587d9bd661093bd575833bd15572dbcf80b4bbcecec10bcebd667bcaf6157bc7e4087bc7596d4bbf07120bb61a7a0bb3a4e15bb37a523bafd75fcbae5b377ba7b2fddba7473f1ba631ba3ba3fb5e4b9c4a930b9a1b450b9720104b9719e2ab9695cedb9653685b960c546b95ca3e5b95247afb913db0bb906c6e1b8f3a84cb8b8e8a6
  | 6, 17 => 0xcd15e7facccc8a9ecca51854cc90497ccc7d1510cc3c097fcb975c33cb849b92cb7a0fdfcb7048adcb1fb958cb1a2b04cb0f3c3ccad7f953cac9b635cab2707aca7bde63ca285eb4ca1a02beca011952c9ea2d62c949a14ac92e8a09c8bad58ec8afae3fc89d7b8fc889fe93c88028c4c8552445c85246a6c8357b33c828dbbbc82744dbc8234bc4c81b1a56c803b5f7c802f5cdc7d9c888c79e27ccc794b6b2c794af50c75cace6c74f6e12c7230208c70c5a48c6fd89a6c6efaa1ec6d99631c69ee3fec68a8c93c621d4a3c614d73bc5f6023ac5ee2296c5c9e9aac58686dfc55adcc7c502080dc4c73bebc474c93ec406c3f6c3db5c70c3cecc72c393d79f
  | 6, 18 => 0xd9bc2e31d9a8cf76d96efa81d96a2915d9302160d92452c5d90b1697d8fccb51d897976bd8665237d854acfdd83c1955d83420ded8078597d7ee9b20d7e1cc10d7bf8d9ad78489b0d76baeb9d7485094d6eadf25d6d828a2d69581d4d67cc18dd5e5d13cd5e459e1d5c59650d5ba5b61d59af1ded5729a07d55324bed454066cd43a869fd3ca8f6fd30d8548d2df8177d2b65212d2a5f73fd260218cd23889ebd2303464d228ce82d214e2d1d1adc1ced19acd7ed1793065d1256833d10a0e7fd0c16583d095e719d07e7903d0473762cf9e104ecf6ae6fbcf53767bcf4432efcf104267ce978d00ce50c8bccda1faddcd8113ddcd56adafcd454fedcd4223a3
  | 6, 19 => 0xe50508b7e4ec07f4e4db98e8e4b59193e4ae5858e458c67ce44b61dae3ef8843e3d806a3e3d77857e3ba6dd9e3b23506e39af613e3128638e2923d9de2627d23e253cb3ae23ff47fe22575c1e1abb9bde1989ce6e164f719e15d3e31e117836fe112c699e0e498f6e0b6be53e0b0c46fe054a0c7e03bb19fe036f3badff0256adfec5b18dfd7cdb5dfcdc661dfcb88f5dfbcf95bdfacfe39debf1ec3deb9fbbcde609f6cde3eef08de3480bcddcda3d4ddcb42edddc41370ddb39b1edd71a4dadd6466e2dd580b4fdd4d3d17dcda30d6dcb029fddc91ce6bdc0a71e8dbf25601dbc2fd6ddbc07111dbaeb072db010e31dad02734daaf4034da929287da0a38ec
  | 6, 20 => 0xeff7e240efc8e41fefbc988fefaaf1b5efa703a7ef8cabc4ef8bcdfbef6b2279eebdc1fbeeb6c0aeeea7e7deee6991afee58d852ee3f0278ee27f9cdee12c54dedf20b3fed652011ecfd23f0ecdb2a90ecd458fcec452a34ec41d777ec2bbba2ebf5ef64ebed4b1aebd12c0feb9e1ad9eb8528a9eb5aa787eb24c538eafe40eeeadcaed5ead6fa12ea77d118ea6e25c7ea012874e9fc6f8de9c53e70e965cbc5e95479fde92b2b22e9208258e8f129c4e8ce8d80e85bc3b8e8197b1de807bb1ee7efdface7e5867ae7480676e723bfc1e65553bee5ee6b45e5e9ecbfe59b1a55e59a4bdce593feb9e57ab028e579ce2be55ed9aae54da7b3e542f83be50d3a86
  | 6, 21 => 0xfc02cecffba0428cfb7bd62efb3db981fb0be4a2fad88e93fad792e2facfb439fac0f34cfa9321d7fa1a97fef9fa5aa8f9e348d9f9ab4702f9963cc4f9127ccbf9113268f8d39dbaf8cfc7b4f80adb2cf79c521ef7751f32f760f6a9f70cef88f6b5bc52f6af865bf664b761f65e2a99f5ece40cf5ad2c0ef585ad9ef576d7ebf574da4bf56314d9f5629414f524d273f4864779f46fc605f4468a17f3ea6d26f3ca7f98f39ec23df39b5ba8f378519af36d449cf353e2dff31d886ff3181916f308600ef3056ed2f2d509fff2ab5983f29c8e57f237bfbbf22e9b43f20afa9bf1dfc445f1494e53f120e095f0ffaaaef0c67649f0939f61f0666687f0089112
  | 6, 22 => 0xffdd78bdffcabaaeff9fd6b2ff99db15ff7df0b5ff66d6c4ff63888bff52eed6ff2ee50eff0316fafe9be3d6fe842064fe6faf54fe6d91adfdf4a2a0fdb3e782fdaefc54fda28674fd93ab53fd90beb6fd73f9f7fd6e64c1fd03f230fceac4e6fcd91e0cfcc76a46fcb5304ffcab9746fca1a5e7fc6939e5fc3c9ebf
  | 7, 0 => 0x12895f3912865704122bc8a911f546a611c9fc59108cbea2106602d21038dfc10feca8e60fb8102d0f52f7e70ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d359d660d31a8270c5bb0680c3afa680c28dbba0bacb27f0b8bbf6b0b5d6d290ae68dfb0ae213d90a6e47250a5f088e0a5133e10a4a180909d73f8709d69a7109508fc6093db6800820a7830801277907852a5a07540f0806d9735906d33f7406c8af81063f5ebf0626d89105a02dba0499b2c1046cf47e0451cc9a043b1bdf0396e73d03490f6b02fbbdeb02ded44202c7e1c602b75e6a028b04db01dd076b01c0cf2f0122554d00f8abef00f26ece00e84b5e00339b29002f4827
  | 7, 1 => 0x241a19e723ca24ee23a42b1a2358f6eb22e094e222d42c94225227cd2232fccd21f40ce021da3c20212e127120c3fe2c20bd10b4200848ee1eb9c8591eb180c41e135a8d1dbf2e791d0c61251c879ee11c7f660e1c59361b1c4478291c1160c61c02e4e51b9b06e31b96e8611b2750f31ae554351acafc521ab4d5741a28899f19e4b47719b15e681983ef5b19728323196939d21957081118bc18ae18b98c20186b8f5c17c2485d1780280516fc488916ed244d169ad4dc169873f5168319a4167ebc1d161ad833161a6e1f1605923f15f35848159b56a615303b8814c25be7147be17a147387c81444561114352eb4141f8fdd140ddc3213b478a2131d3b54
  | 7, 2 => 0x3a2919be39ab2b1a3913ae5c38d4e1af3889bf72386dc6753849566837c1829f376a4f69375d2beb375c328c3661bf2535db2393358f846f35895b04358261573578c84e352ef43834bd92e333ac4949333c765831dfadd331c49cd931c32ec331b30d7c315f0dca313507a63123d1e430c2219f30b17a1b30a941482ff00c9c2fda20902ee5f83b2eb1aa0b2e97aff22e7627092db401b12d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2c4612372bb186fd2ba13a5c2b5379482ad82ba32ad2a9b42aa950482955dcb1292e66d928f185fd28a5bcb42861581826c74c0626b609292616df21257200952563fe1925029ba324f1d90e242a74e0
  | 7, 3 => 0x49d837ae49c137dd4969bbff49579d5148e4e5c048bfad1f48be36e948bd6fe848a30f48487c560147c0936847a51ae0479295b9477294e6470ecdb246f3f1d646e757da46d9577146cd9c504691d9b8467f515d46514a8f45d1eda145a5e8304541e848452de031452bb7f64514c0b444efaef644aae8624488eff64433319843cfd02243a4ce5742d860fb42a809fe419260b74102d7c740fd5c89409f8ab4408d4406400015073fd89f2f3f1911403f11611b3efea07a3ef2c9303eca17bc3e51fe3b3e22f7d83da2639c3d7b1e3a3d084ce73cc117773ca49d893c05e1c63bcc4b8e3ba453603b9517d93b8c25f93b8834553aefec363a9cdd1a3a43de83
  | 7, 4 => 0x608a602b603fd0126013f4556001d5a75fecffb25faaa4325e4f53365e4e7aea5db7a25f5d017f515c6222725bcd8fcd5b8b47325b69e4945b1760205a910ab55a24f22f5a0f56b159bf3e13595bb8d45931249a58bcfd2358871ddb572c39ee563d6c9d563a3637560409b255fdc57d55e7a0d6559741d6557a73a0555e780a54bb1162542b0a20537f76e652b23514526f455b52652dd55252bd0d51d26b8150d632f750c1bb7d509f8ca3509cfade5062e44250429db54fd352fa4f2308104f1c75a54e828a574e793bc74e26b9014d2885244cfebf194cd3f7294cae6cf64c9baf514c8d80f44c50a0f34c1021324b8b4c2a4b550f714b36c4a04b0d4654
  | 7, 5 => 0x748bed8273ba132f739f2b397319db9a7278be2071e7969571e3fb2171cfa26f71631f677128b497711403f86f7a8d556f36b6b86f1f7e7a6f0d25076f014b916ef5db166ef35e706ee55b736e85e98a6e52937b6d7b8cdc6d5d4dc16d08e2276c322cc86bee9c076bbf6b7e6ba4e8a06b3a220b6afb3f026ad542766a9da52b6a75398c6a7438dc69da458569d3200c69904ec96986998d69415288690b0d3968e6a6606874221a686021f6679e3ab8673423ef6722ad0067108e52668b0c226640f86d660e5a6c65ebaf43659019af655e0be164bb1a68644d15206438425e6430b85d63ff7f4763d8096f62a89ff761d2dd3a61b0ce8d61279f2a60c081b7
  | 7, 6 => 0x8b02f4388ae474e18ac1d3288a7a9a9d895dd9a188c8f860878389bf872633628708e945868acfaf861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c6857f37778547b550851f22be84fccbd184d2c17584135e9584013fe783b31a7d83490ab08319913682cb3e9f825d3957824f20f6824ebd7681555e53813e6f728130b34b8128f3f38077f7198052bc10804dee4d7e31995e7dd7bdf57dc3c7c37db3707d7db0481d7c3a52057c10b6727b901b097b7c8fb07b592f407ad078527a98c0657a5ac63379fc07f6795af53879200ff078e4f5a278ba6f2e78684e6277cbd182773a3b4c770282c076d9ecb176bb42fd76abcfae764d3db575a33707
  | 7, 7 => 0x9cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b9526e99b4c7f429b0132a19a7f96a99a31aaa699ca9ecb9990e4099982f7c79972845b993e76f19914f27f98a6ec689839f57d97e410729794217297941ecf975031b796f519d9967edfc89668f5c095feb81b956af0e495546bd094ffe11f94ea215094dbd1b494acc9529492ddb2947f4d4593b35b3e935864a69353153f92c42ceb92a935379244de839242763791ffdd07911bcb6190dec3a290943691902d5b0c8ff96af68f8b65ae8f0950aa8ed4acb68e82677f8d8425078d0214918cac4f718c97eb368c62b7b28c0b847c8b9a7c8c8b3625d88b33f1af8b1d15ca
  | 7, 8 => 0xb1838f47b0b62913b0b06ff8b03b1c5fb0316723afd73875af99e6ccaf359018aeeee7d9ae08364cadf473f8adacd301ad7136f2ad1974e1acd99b96ac911da0ac584a90abf1c0c1aba7945fab7128a0aabb0592aa6b1466aa1ba8b3a9bb98f1a99d0106a9536d8da8fc3611a8aceb64a888922ba837e8f9a7de7870a7cc66c2a77db8c7a77550a7a6ea9da8a6d91c97a6bea662a64e8b36a6304a8da5ef21d7a5e53bfca5dd0329a5cfa42ba5bb71b5a59a5c9ea5312b42a4234630a3bebdf8a3ac4ce7a31a70daa30cf008a304b735a1f4e361a0e18795a0c6aa12a039bc459fd23c049f57d0349f439daf9e626cf09e60f45a9deb9d439dd97e959d44baad
  | 7, 9 => 0xc70c5a48c692210fc66c1ee5c629c73fc5ca4838c5c9e9aac5a6a101c58557c3c5825014c51c98aac437aadcc3d12e09c3827a75c3753fb4c3101f35c2d474bfc2157f87c18ac36bc182a07dc11b76cfc0d361dbc09467eac088584ac060a091c02871dec026c9e4bffa0036bff74d00bfb0bb14bf8bfaeebf75efa6bf74c458bebd2cbbbe769f18be620e8cbdf4d4f6bd90d5bfbd15572dbc327097bc1d1430bae239e0bab4727aba47a138ba427f45ba2b822dba11faf3b9c4a930b9653685b91fed18b8db3bf4b7f96484b7aa7e56b7794bf6b749d50ab70d940eb6e02c80b5e0fc76b5c668b8b40748eeb3034916b2fa4587b275c1e6b2383e46b19e29ac
  | 7, 10 => 0xdd44ebefdd3b2710dcf66048dc851221dc754a8cdb2c04c2db27b5cbdae1e332dabcacbbdab6ff36daaf4034da5e734ed97c8480d8c496b1d8387e39d7ca020fd7c3a15ed71460e3d6a4388cd65b2656d6443990d6363344d5f72ec6d4cc5423d44580a7d43a869fd423db70d35f5289d358ca24d2c7c583d2b37aa2d271ba71d2598addd24ac501d175aa0ed111535ad0e21cd5d0bc3a17d0926277d0145ca1cff609b7cedaf033ce16f6e3cdef810bcdc8ba32cd52d7cdcc3c097fcb78c448cad7f953caae28b9ca86cefdca32ce43ca323fe6ca1a02bec9d81675c9b1feafc9ad816cc98e47ffc972257ac90dcec6c87c4895c82a4e78c7abb727c75b6fd1
  | 7, 11 => 0xf029071eef7c4fd9ef2e9b0feee8ad45ee9b0dd6ee18b783ee12c54dedacebaced6973f8ed652011ed1e51c1ece046c1ecdb2a90ec663512ec4ae460ec271b1aec1da970ebffa542ebed4b1aeb7c0bb4eb406b8feace13c6eac36ef1eab44034eaac3b0bea5d6b67ea5d0618ea483678e9a376e3e9877a69e9430aa7e9208258e8f3ed30e8a202a5e7baf5ffe78c552be7311744e72b167be6527f1ce604fcffe5f2c308e50d18f3e4e004dee45de151e4386609e407de2ee3412cc1e2e2b38ee2a22ed1e2760958e1f09bdde1edd638e183f5d5e173acfee159424fe0e498f6e03bb19fdf890945df1b03fdde53bb01de355179ddc41370ddb2f137dd8613dd
  | 7, 12 => 0xffcabaaeffb3f673ff9fd6b2ff123350ff0a3806fee14d72fe971ab2fe3ef46efdf4a2a0fd76da79fd1304b1fcf71076fcd91e0cfc4e4806fc327fb3fbadfa39fba0a51cfab21684faa3a2ccfa4e329afa359d84f9554771f92dd199f8ec2452f80adb2cf8037aa5f7e1aeb9f79c521ef7096ae6f68b6510f61649e1f542c7dcf4b6683ef46969daf43dcd05f43c55a5f3caa704f3b2e47ff3181916f2c3d571f1dccc71f168ee5bf0ef3257f0a9d6b2f07125e4f071128bf05ab396
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b91fed18b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959990e4099437159c8ff96af68f8b65ae8302b3d677cbd1827319db9a69904ec962a89ff75d017f515c6222724e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c00000a0a0a0a0a0a00000ff00ff00ff00ff00e0e0a0a0c0c00000ccccccccccccccccffff000000000000ffa0a0a0ff000000c0c0c0c0c0c0c0c0
  | 0, 1 => 0xf0f0f0f0f0f0f0f0ff000000ff000000a0a0a0a000000000ff00ff0000000000c0c0c0c0c000c000a0a0a0a0a000a000ffffffff00000000ffff0000ffff0000
  | 0, 2 => 0xffffc0c000000000c0c00000c0c00000ffffcccc00000000e0e0a0a0e0e0a0a0cccc0000cccc0000ffff0000c0c00000c0c0c0c000000000a0a0a0a0a0a0a0a0
  | 0, 3 => 0xfffff0f000000000ff00f000ff00f000fff0fff000000000f000f000f000f000ffff0000cc000000cccccccc00000000aaaaaaaaaaaaaaaaf0f00000f0f00000
  | 0, 4 => 0xf0f0f0f0c0c0000000000000ffffffffff00aa00ff00aa00f0f0a0a0f0f0a0a0aaaa0000aaaa00000f0f0f0ff0f0f0f0ffff0000ff000000aaaaaaaa00000000
  | 0, 5 => 0xffa0a0a0ffa0a0a0ffaaaaaaff000000a0a0a0a0ffffffffffff0000f0f00000f0f0f0f000000000ff00ff00ff000000cccccccccccc0000c0c08080c0c08080
  | 0, 6 => 0xff00ff00f000f000ccccccccc0c0c0c0cccc3333cccc3333c3c3c3c3c3c3c3c3ececa0a0ececa0a000ff00ff00ff00ff0f0fffff0f0fffffffeeaaaa00000000
  | 0, 7 => 0x3333333333333333ffffffffff00ff00aaaa8888aaaa8888aaaaaaaaaaaa0000ffffa0a000000000fff00000ff000000cccc8888cccc8888ffff0000cccc0000
  | 0, 8 => 0xa8a8a8a8a8a8a8a85f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f0f0f0f0fffffffff0000ffff0000ffffffffaaaa00000000ffaa0000ffaa00000000ffff3333ffff
  | 0, 9 => 0xaaaaaaaa88888888cccccccccc00cc00aaa0aaa000000000ff0000ffff0000ffff00ff00c000c000f0f0f0f0f0000000fff00000fff00000aaa0aaa0aaa0aaa0
  | 0, 10 => 0xcccccccccc000000ff00ffffff00ffff000f000fffffffffffff0000f0000000ccc0c0c0ccc0c0c0f0f0f0f0f0f00000333333333333ffffff00ff00cc00cc00
  | 0, 11 => 0xf0a0a0a0f0a0a0a00000ffffffff0000aaaaaaaaaa00aa00ff00f000f000f000e0e0e0e0e0e0e0e0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaaaaa0a0a0aaa0a0a0
  | 0, 12 => 0xf0f0f0f0c0c0c0c00f0ff0f00f0ff0f0a0a08080a0a0808000003333ffffffff33333333cccccccccc33cc33cc33cc3355555555555555558888888888888888
  | 0, 13 => 0xff000000f0000000ffffff00ffffff00c8c8c8c8c8c8c8c81f1f5f5f1f1f5f5f5757575757575757f0f0f0f00f0f0f0f00ff00ff0fff0fffff00a000ff00a000
  | 0, 14 => 0xf0f0f0f0f000f000fff00000f0f00000ccccc0c0ccccc0c0ffccffcc00000000cc00cc00cc00cc003333cccc3333ccccff00c000ff00c000a8a88888a8a88888
  | 0, 15 => 0xf0f0f0f0f0fffffaaaaa0a0aaaaa0a0ff000000cc00000000ffffff00ffffffa5a5a5a5a5a5a5a5fff0f0f000000000a8a8a8a8a0a0a0a0ff00ff00f0000000
  | 1, 0 => 0xff00cc00ff00cc00f0f0c0c0f0f0c0c01f1f1f1f1f1f1f1faaaa5555aaaa5555aaaa888800000000ccc0ccc0c0c0c0c0ffaaaaaa00000000555f555f555f555f
  | 1, 1 => 0xffc0ffc0ff00ff00fffcfffc00000000a0a0aaaaa0a0aaaaffff888800000000aaaaaaaaa0a0a0a033333333ffffffffaaa0aaa0aa00aa00aaaaa0a000000000
  | 1, 2 => 0xf0f0f0f0f0f0f0fa8a8a8a888888888f0f0000000000000ffff00000000ffff0000ffffffffffffffffc0c0ffffc0c0fcfc0000fcfc0000ccc0ccc0ccc0ccc0
  | 1, 3 => 0xf0f00f0ff0f00f0fffffffffc0c0c0c0aaaaaaaaaa000000fff0fff0ff00ff00aaaaaaaa55555555ffffff0000000000ccccc0c0cccc0000f0f08080f0f08080
  | 1, 4 => 0xc0c0ccccc0c0ccccf00ff00ff00ff00ff0f0c0c0f0f00000f0f0f000f0f0f0003333ffff3333ffffa8a8a8a80000000000000f0fffffffffeeee0000eeee0000
  | 1, 5 => 0xffff0000aaaa0000eeeeaaaacccc0000aaa0aaa0a0a0a0a0ff00ff0000ff00fff0f0a0a0f0f00000999999999999999900ff000000ff0000fff0ff00fff0ff00
  | 1, 6 => 0xc8c88888c8c88888a0a0a0a080808080cccc8888cccc0000aaa8aaa8aaa8aaa8aa55aa55aa55aa553c3c3c3c3c3c3c3c0000ffff0f0fffffffffffffffff0000
  | 1, 7 => 0xf0f0f0f0fff0ffff0e0a0a0f0e0a0a0ccccccccc0c00000ffc0ffc0ffc0ffc0c000c000c000c0003737373737373737fafa0000fafa0000fffc0000fffc0000
  | 1, 8 => 0xffaaaaaaffaaaaaaeeeeaaaaeeeeaaaa55555555ffffffffa8a0a8a0a8a0a8a0cccccccc33333333000fffff000fffffa8a8a0a0a8a8a0a0ffffccccffffcccc
  | 1, 9 => 0xffccffccffccffccffffffcc00000000afafafafafafafaffff0fff0fff0fff0eeeeeeeeeeeeeeeefffffffff0f0f0f0ff00aa00ff0000005f5f5f5f00000000
  | 1, 10 => 0xffaaffaaffaaffaaaa00aa00aa00aa00f0f0c0c0c0c0c0c00000ffff0000ccccfffffffff0f00000cdcdcdcdcdcdcdcdfafafafafafafafa0f0f0f0f0f0f0000
  | 1, 11 => 0xffffffffcccc0000fcfcfcfcfcfcfcfcffff0f0fffff0f0f0f0f00000f0f0000ff00fff0ff00fff0cfcfcfcfcfcfcfcff0f0f0f0f0f0ffffffffaaaaffff0000
  | 1, 12 => 0xfffff0f0fffff0f0ffff000fffff000f5050505050505050cccccc88cccccc8800ff00aa00ff00aaffff0000ffcc00000f0f0f0f000000005555555500000000
  | 1, 13 => 0xf0f0f0a0f0f0f0a0f8f8f8f8f8f8f8f8aaaaaaaaeeeeeeeeff00ff00ffffffff00000000ff00ff0000ff00ff00f000f0aaaaafafaaaaafaff0f0f0f0f0c0f0c0
  | 1, 14 => 0xfcfcccccfcfccccc0055555500555555cccc8080cccc8080cececececececece3333333333330000f0f0fffff0f0ffffffffffff0000ffffaaaaaaaaafafafaf
  | 1, 15 => 0xafafafafaaaaaaaa00005555ffffffffff00ff00ff00ffff0000555500005555ffffccccffff0000ffffaaaaffffaaaaffffffffaaaaaaaa0c0c0c0c0c0c0c0c
  | 2, 0 => 0x3333333333003300aaaaaaaafafafafa333330303333303055554444555544440a0a0a0a0a0a0a0aaaaaaaaaffffffffffffffffcccccccc3330333033303330
  | 2, 1 => 0xccc8ccc8ccc8ccc8aaaaaaaa80808080ff00ff0fff00ff0faaaaaaaaffffaaaaf0f0f0f0f0f0f0003333333330303030000f000f000f000fcccccccccccc8888
  | 2, 2 => 0x5555555555005500aaaa8080aaaa8080fcfcfcfcf0f0f0f0afaaafaaafaaafaa00f000f000f000f0f0f0f0f0f0a0f0a0f3f3f3f3f3f3f3f3afafafafffffffff
  | 2, 3 => 0xaaaaaaaafffff0f0ffff0000cfcfcfcfccccccccfff0f0f0fff0f0f0fafaaaaafafaaaaa0000f0f00000f0f0f0f0f0f0ffffffffffffcccccccccccc
  | 2, 4 => 0xff0fff0fff0fff0f0f000f000f000f00ffa0ffa0ffa0ffa0ababababababababff00ffccff00ffccffff0000fafa0000ffccffccff00ff003232323232323232
  | 2, 5 => 0xcccfcccfcccfcccffffffff000000000f0f0f0f0f0fff0fffffffffff000f0003030303030303030eeeeaaaa000000000055005500550055fff0fff0f0f0f0f0
  | 2, 6 => 0xf0e0f0e0f0e0f0e0f0f0f0f0a0a0a0a0afafafaf00000000ffff0000ffffffff0f0f3f3f0f0f3f3fff000000ff00ff000000ffff00000000ffffaaaaaaaaaaaa
  | 2, 7 => 0xffffffffcc00cc00afafaaaaafafaaaaccccccccccccc0c0a2a2a2a2a2a2a2a20f0f0f0f3f3f3f3f333333333f3f3f3ff0f0f0f0f3f3f3f3afafafaf0f0f0f0f
  | 2, 8 => 0xf0f0f5f5f0f0f5f50303030303030303ffffa0a0ffffa0a0aeaeaeaeaeaeaeaefcfcfcfc00000000fcf0fcf0fcf0fcf0ccccccccccffccffecececececececec
  | 2, 9 => 0xf0f0f3f3f0f0f3f3c8c8c8c8c0c0c0c0ffffffffa0a0a0a0ff00ffffff00ff000000000000ff00ff000000ff000000fffffff0f0f0f0f0f0c0c0c0c0cccccccc
  | 2, 10 => 0x33333f3f33333f3fffff0000ffaa000000ff00ff00ff0000fffafffa00000000f0f0f0c0f0f0f0c0fffcfffcfffcfffc0f0f0a0a0f0f0a0a0000ffff00ffffff
  | 2, 11 => 0xffffffaa0000000050505050f0f0f0f0ff00ffaaff00ffaaf0f0f0f0e0e0e0e0ccc0ccc0cc00cc000000ff000000ff00000000000f0f0f0feeeeaaaaaaaaaaaa
  | 2, 12 => 0x5555555544444444ffff0000fff00000eaeaeaeaeaeaeaeaaaaaaaaaaaaaffffc8c8c0c0c8c8c0c0ff00ff33ff00ff33ffffffff000033335050505000000000
  | 2, 13 => 0xaaafaaafaaafaaafccccffffccccffff0000cccc0000ccccaaaaaaaaffaaffaaffffffff000f000f0000fff00000fff0e0e0c0c0e0e0c0c05555555550505050
  | 2, 14 => 0xf0f00000f0faaaaaaaa0a0a0a0a0f0f0f0f0c0c0c0caaaaaaaa0000aaaaf0a0f0a0f0a0f0a0ffff3333ffff33333333000033330000333f333f333f333f
  | 2, 15 => 0x55555050555550500f0f0c0c0f0f0c0c00000000fffff0f0ffffffff00000f0f8080808080808080ffff0000ffff00ffcfcfcccccfcfcccc3333222233332222
  | 3, 0 => 0xffff0000ffff33331111555511115555ffffffff00005555fffffcfc00000000ccccccccccccffff000000000000ffffaaaaaaaa22222222ff003300ff003300
  | 3, 1 => 0xffffaaaaf0f0e0e0f0f0e0e0ccccccccccc0ccc0ffffff00ff00ff00eaeaaaaaeaeaaaaa00000000f0f0f0f0aaaaaaaaaaffaaffff555555ff555555
  | 3, 2 => 0xffff00003333777733337777ff33ff33ff33ff333300330033003300ffff8888ffff8888ff00ff00ff33ff33ccccccccffffffff00000000cccccccc
  | 3, 3 => 0xffff0000ffff0f0fcccccccccfcfcfcfbbaabbaabbaabbaafcfcf0f0fcfcf0f0aaaaaaaabbbbbbbbccccccccc8c8c8c800000000555555550000ffff0000ff00
  | 3, 4 => 0xcccccfcfcccccfcf00ff00cc00ff00ccffff0000fcfc000000ff00f000ff00f0ffffffffff000000cfcccfcccfcccfccccccccc0ccccccc05454545454545454
  | 3, 5 => 0xbbbbbbbbbbbbbbbb22222222222222220f0f5f5f0f0f5f5f0000ffff0000f0f0fffa0000fffa0000ff000f00ff000f00c8c0c8c0c8c0c8c0ffee0000ffee0000
  | 3, 6 => 0xccccc0c0c0c0c0c0ccccddddccccddddf0f0f0f0c000c000fcfcfcfcccccccccffff0000eeee000000000000ffffccccccccc8c8ccccc8c8f0f0f0f0f0f0a0a0
  | 3, 7 => 0xff00ff00cc00cc5550555055505550ff00ff00ff0fff0ffaf0faf0faf0faf00f0f0f0f0f000f0000330033003300333333333333ff33ffcccccccccc88cc88
  | 3, 8 => 0xaaaa0000aaaaf1f1f1f1f1f1f1f1ffeeaaaaffeeaaaafffffafa00000000ccccccccc000c0000000333300003333f3f0f3f0f3f0f3f0ffffeeee00000000
  | 3, 9 => 0xfff0fff0ffeeffee00000000aaaabbbbaaaabbbbff00ff55ff00ff55cccccccccccccc00f0f0f0f0f0f0c0c0e0e0e0e0c0c0c0c0aaaaffffaaaaffff
  | 3, 10 => 0x5555555555550000f0c0f0c0f0c0f0c00505050505050505ffffffff0f0f0f0f00000000333333331111111111111111ffffffff333333333333333300000000
  | 3, 11 => 0xfefefefefefefefe00cc00cc00cc00ccfafafafaaaaaaaaafffffffffafafafacccccc00cccccc00fffff000fffff000faaafaaafaaafaaa0e0e0e0e0e0e0e0e
  | 3, 12 => 0xeeaaeeaaeeaaeeaaff88ff88ff88ff88ffccffccccccccccffccff00ffccff0000ff00ff00000000fffffafafffffafacc88cc88cc88cc884444444444444444
  | 3, 13 => 0xffffffaaffffffaaffaaffaa00000000ffeeffeeffeeffeeeeeeeeeeaaaaaaaaffffffffaaaa0000ffffffffffffff00ffffaa00ffffaa00ffaaffaaaaaaaaaa
  | 3, 14 => 0xffaaffaaff00ff00eeeeeeee00000000ffffffffffffaaaaeecceecceecceeccffffffffeeeeeeeeffffffff88888888fffafffafffafffa5555000055550000
  | 3, 15 => 0xffffff00ffff0000fcccfcccfcccfccceeeeeeeeccccccccfafafafaf0f0f0f0fffffffffff0fff0ffffcc00ffffcc005500550055005500ffffffffffffcccc
  | 4, 0 => 0xffffeeeeffffeeeefffffffffffff0f0ffccccccffcccccccccc000000000000fffffff0fffffff0fffffffffcfcfcfcffffffffffaaffaaffffffffaa00aa00
  | 4, 1 => 0xffffffccffffffccffcc0000ffcc0000ffaaff00ffaaff00eeeecccceeeeccccfafafafa00000000fafaf0f0fafaf0f0ffffffffffccffccfffffcfcfffffcfc
  | 4, 2 => 0xcccccccc8888888800aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x240106003405c05058104054050501340080501c104048050441040080103c0340080e0000d40200c02c0a4024080040040080501c06400805010034
  | 5, 0, 0 => 0x24080bc050014020b80503c035020050002d0994090b005000105048050ac030654020a80f0a419502408014140a14020142700c19502005000100994090942400c2350240e06003041408014030642250840c03c0308141f0781800c1950201d0700006541b0140f068195
  | 5, 0, 1 => 0x540503c130f54020380f00c3c50ec05060030654080141400c2650243a01400065409020050503950243801400041409020050000a5020370ac360654090140f0d419502408000100c9409020050d0195024080143300141503c130643250240e000190c54080c00503c035
  | 5, 0, 2 => 0x240e0900308d40203c290643250201d014001214090140011c43502408050030c94150200500010502408014461154080dc030644450741c00c1910d4421040503c035024080140400d41f0381800c1950b0050ac0304140503c1a0644050b0050ac190fd43e0200c000105
  | 5, 0, 3 => 0x24080140b02941f0141800c1950205003c1a13d4210300f1381950201d07003135408014000342650244c03c0306540812c2b00019507449014000654080741c00c1050240e060030354080dc2b00c2050201d070190fd4020384a00c1950e00e03c1a0654091241c00c485
  | 5, 0, 4 => 0x20050005a0994090200500059500805128030654380140f0681950240e00c100c5409014101144350240e060031614020380f15c1950240815800041409020000343250201c00c191554540142b00c1951080503c3908d4090381814c19500805148030f14020140f064515
  | 5, 0, 5 => 0x80503c570654090200511c4550e00503c1a0814020145200c6150201d014001854090204b0001050240e060000414090200e16c6050240e0605f00d40503c030645e50200c03c4e1754081702b00c1950b0050ac030354420200516c035024050004810d41f0141800c205
  | 5, 0, 6 => 0x20370ac000654080ac0306469502449014000414091a01800c10502408000460c9438014670681950240500c1919940902005000655048050ac00065408014001182650140f04c19191409020500001050200503c1918d4090200f1881950240e0600311940902005000065
  | 5, 0, 7 => 0x2408014481154081d00f1cc20502412014000414090140f064725024710600006540902005000705014000404309941f014030643150b06f0ac030654420142400c2350246e0380004140903818064455024080386d0414090200500c6c502408014001ad4080146a00c195
  | 5, 0, 8 => 0x80503c290f14150140f04c61502408014001e541f01418000195024000403210d42c0ac030643250080e148030654081e02b00c1950201d03800065402014180002050200c1dc031854091d8050001950241e060750654090200501c0650240e060100fd4210300f00c5d5
  | 5, 0, 9 => 0x2408078000414080740500019502408000470c94381f40f06819502418000191f14760142b00c1950205003c1a0814370ac030644350200c1dc030294090202500010502408014031ed409020370001051e80e060030654020380f00c205020050004709940912405064455
  | 5, 0, 10 => 0x3818000190994080141011426502408014820414020145200c0650205019c1a065409038181d41951e805060030654080dc2b00c105008810380f00d4020140f0a4615020370ac190fd409020050008050080500c191fd43b0141800c105008051480306541f0141800c7e5
  | 5, 0, 11 => 0x24080380004141f0141800c10502487218130654150380f04c19507c05060190fd4091d80500c10502408040450c94091580004043502005000480994090380f04c3d502408014602154090140f00c8450540503c1320d4120140f068195008051480308140807405000205
  | 5, 0, 12 => 0x20370ac03035409020050008d50540503c1306540912400064325024080381400d48c0140f04c1951082503c0308d409060030407c50e00503c1a0414091040503c3950b0050ac0322d4380140f0648a5024080140022541f0141800c88502408000480c944901400064265
  | 5, 0, 13 => 0x249201416041409038910001950540503c1308140e060030402650240516c6010d4020380f0002050200c1dc03081409020050002d50244907090065417020050001050240823c000414020141800c0d502408014001354020380f0a41950208e0140006540902005000105
  | 5, 0, 14 => 0x24080145b0e54091241c000195024080140025941d1241c00c1950200004032099402014520001950240e254000654940140f00c1950080503c290654090200e0000d5054052181306540e03c030809350242f0381800d48c0380f00c195024080141400d4080741c00c485
  | 5, 0, 15 => 0x24051b41010d4090bc0506003502408014070414090200e0005850200503c0326d49a0380f00c2050080503c990654020140f0a42050082a03c030f14090389800c1950145200c1924d4420380f00c2350e0050681925d4090200502c105024080040f00d402014520a4195
  | 5, 1, 0 => 0x80503c070654020380f0803f5024080140028940506003064a151080503ca000d4120140f0441950240527c030654090200e17c005108080140004149e020050441050b0370ac030654091040509003502408014000354020380f00c9d50209c0300006542c0142b00c615
  | 5, 1, 1 => 0x200c1dc000654090200529c1050244901400121409020a600c19500805294030654020145201c1950240e290000654020382b0001950540503c1928d4090200e0004650240801400161409020050005a50200c1dc4e06541d014000644350201d070031854090380f280605
  | 5, 1, 2 => 0xe00f068190c940801400064555008052ac0306540902005000465024080140f2a940902000040a950244907003041409020680001050201d014001354090200517c00507c1800c190c940801400164265024a8038000654020145200c1050201d01400041402014520643f5
  | 5, 1, 3 => 0x200c1dc0b065408074050644550080e00c2025d4081bc2b00c1950080503cae00d402014ab00c2050b0050ac3606540902005000ad502402038000414090200505000502408014141814082b00f00c1950240e0001010d42c0382b00c1950240e060001854020380f00c0d5
  | 5, 1, 4 => 0x20370ac0322d4081e80e000195024050001010d409124050006150140f0a41924d40908405000105024050008d10d42c0142b00c19505c05060030654080145b180265024080380011d4050ac03064b152c0020140004140c1dc030644352bc0e03c030814210307700c195
  | 5, 1, 5 => 0x2408014002d940203c030807c50ec0801400041409078180001950b0050ac030814150140f04c1050240816c600c94020140f2d419502408014002d14080307700c1050240803c032cd409020050a01050200c1dc190fd409038a400c1050b00500c1911140902005064b25
  | 5, 1, 6 => 0x80503cbd0654080741c00c20502408014140fd409020bc2ec1050082a148030654080146d04026502408014102e94090200e0404550080503cb5081409038b900c10507c05060750654081e805000195024b8014000654080307700c5d502408014b70414090141400c435
  | 5, 1, 7 => 0x240801400311409014000344350e05003c1a0654080140f30c19502405000193094090206d0403250242503c3908d40902005000c15024c00141404d40803003064bf502408014be00d4020140f0a410502408038001214020a80f00c205024081c4000414090781800c7e5
  | 5, 1, 8 => 0x5c0503c160654090381800020502408000101f14021480306432505c0503c130654080740006432502408014001214090388604c195020370ac03185415014130649750200c03c4e0814091240e0001950080e03c0331540903818000195024080141011541f02005000105
  | 5, 1, 9 => 0x24080a8000414090380f0e423507c0506003185408038000402650b0050ac0006540921c0f04c3d505c0506000065408008050000d50240529c1010d40931c0e06000502449014000654080741c2401950540503cc604d40812c2b00c1950240e060031f94090781800c105
  | 5, 1, 10 => 0xe00503c1a1854023240f00c205024080140d1154090202f0380050082e0380f00d40902087000105024490140008140902005000c85024050004610d4380140f0684f50548703c1306540201429064975
  | 6, 0, 0 => 0x90200e090030658000201d01403064976000090200500c19341800024080380f32c606000080140f00c2024d800024380140f00c20600009020cf01400041800338080140f00c196000150200503c030658000240801403334106000081e80e03c03065800024cc1240500019600009020cc07003041800108080140f32c036000080146700c19099800328050ac03064436
  | 6, 0, 1 => 0x90200536403065800360020140f00c196000090208600c190c98000246e0380f00c6160000935c0f00cd610d80002408014d500c196000000200500010099400024080140f0000d6000090140f00c193518000240801400064976000d3020050ac03065800024080140f348196000000240e06003041400024080600304032600009020d100c100c98000240801495000196
  | 6, 0, 2 => 0x90200519c1a0658000240503c200fc436000090200f00ce00c980037c020140f00c196000ca020050ac190fd80002405378000644360003e0200c03c030818000240835c05090036000090200503c100fd800024dd01403064dc6000090140f00c5d10d800024db03c03064436000090200503c201158000240803c000647c600009020053681925d800024210140f00c5d6
  | 6, 0, 3 => 0x420200503c0308d800024380146700c196000090200500ce525d8000140f00c6110c26600009020050a41925d8000ec080140f00c106000ca020050ac030418000241e03c1800c196000090200503ce40658000240803c03064e36000093880503c0306580007c080140f00c7e60000902005000193858000240819c0306432600009020051dc031858000240800c1925ca96
  | 6, 0, 4 => 0x902005218030f58000240835c0f3583f6000090142b0001910d800020ec03c03064eb6000090202e0380f00d8000240503ca7064436000090200f00c193a9800024080140f00ce96000090200526003065800024080140f318006000150200503c0308180002408014e800c1960000939c0e06003065800024080140f318606000093980503c030658000201d01403000196
  | 6, 0, 5 => 0x9020053bc03065800024080380f00c8b600009020c903c0308180002408014ee000196000090200536800065800108080140f0e419600009020050002025d8000240e00c1925c436000090200503c5d0fd800024080380f1d4196000081e80503c03065800024b80140f00c1960000002408000100c94000200503c033b4266000093000503c13041800268080140f00c206
  | 6, 0, 6 => 0x903c031843210d800024080147700c0a6000f10200503c030818000200e03c00064266000020140f00c2010d8000240203803064976000080140f1843f099800054080148600c196000090200500c7e25d8000240801413000106000090200537800041800024080142400c19600009020053682025d8000200503c90064266000d80080503c03081800024080140f00cf06
  | 6, 0, 7 => 0x90200e0643f25d800024080140f0d88b60000902005368193e180002408014f7000196000090200e03c033d98000240833005000616000090200503cf506580007c0503c0306443600009020053d01925d800024080140f064f36000090202a03c0006580002408014f2000196000090205603c030658000240801400058106000092bc0e03c03065800008050380f00c206
  | 6, 0, 8 => 0x93e82503c0308d8000240803c90064326000b00080500c1925d800024e70141800c196000090202a03c290658000200503c4e064266000420200f00c190c98000240803803040976000090200500c19215800024080380f00c486000090203703c031858003e4080140f00020600009020050ac00041800000080dc2b00c195000090200509c030658000240821c0f000196
  | 6, 0, 9 => 0x90200500cff25d8000200503c03064fe600009014030649710d800024080140f1d4196000090840500c1925d8000240503c03064c260001f0200503c190fd800024083f40f00c196000090202e0140f00d800024080142400c206000090200f1843f0c9800024080940f00c616000090140f00c233f1800024080140f280606000080080503c200fd800024fb0140f04c196
  | 6, 0, 10 => 0x9020050001940d800024080780f00c616000090200503c0040980002408014a4000196000090200503c001198000240f00c191f043600008008050ac000658004040803c1a064326000090200519c032d98000240e03c1800c196000090205603c03081800024080145b0001960001f0200503c03041800024080140f06500600009020050500304d8000240503c03034436
  | 6, 0, 11 => 0x939c050600308180007c080140f00c886000090200503d08065800024080140f065076000080140f368190998000240203c030647c60009e020050ac030658000242c0142b00c196000090200f138190c9800404380140f068196000090200e00c00041800024080140f00d066000080140f00019099800024080140f065056000090200503c03411800024490380f00c196
  | 6, 0, 12 => 0x90200500c1025d8000200503c033942660000902005378191158000001f0141800c195000090b00503c000658000200503c2906426600009020a801400065800024080140f0343f600009020050643f25d800024cf03c730644360000803c03064a9099800024080380f00c3c6000d30080503c030658000240503cc600c436000090200500019425800024080140f00cf66
  | 6, 0, 13 => 0x90210d03c030658000380f00c1910c266000090200503c034318000f8080300f138196000090200f000190c98000240e03c1800c206000090200e1dc03065800024080150b00c196000b00082a03c030658000240803c030407c6000090200503c19429800328080142b00c0d600009014030809710d800024080140f1d4206000080740f00c190c98000240803c190fc7c6
  | 6, 0, 14 => 0x150140f00c130658000080e03c03064266000090205003c030818000200503c031f8266000090200503c03441800024080140f43c19600009020d700cd625d8000242a03c03064436000090201d07003065800024080142b064456000090200503cc60fd800024080140f0010e6000090200f368190c9800024380140f000196000093000504c1925d8000200503c00080266
  | 6, 0, 15 => 0x80080503c030358000240803c03394326000090200500c00041800024080151200c196000090200e03c0313d8000248703c0306443600009020050803f25d8000240801400064dc60000931c0e03c1800d800024080151100c106000000e00503c1a0654000240803c29064326000091240503c03065800024381f40f00c19600009020cf03c730418000240801403174976
  | 6, 1, 0 => 0x90200f000200c98000b00503c2b00c196000080380f0643f099800024080140e000106000080140333497099800024c00140f318136000091580f00c6110d8000200500c6125c2660003e0200c03c00065800024080384a00c19600009020050001010d8003e40503c03080436000090200503c000f58000202c0142b00c196000090082a03c030658000240801418000616
  | 6, 1, 1 => 0x9020cc038000658000080e03c03064206000090200503c00459800024080380f00c616000090200545400065800024080140345097600009020050ac00035800054080140f0001960004202005090030658000200e03c03040266000090202a03c190fd800024fa0380f00c23600009020000643244d800024080140f000c560000902002014000418000240503c00040436
  | 6, 1, 2 => 0x90200546c03041800024080140f064516000090140f0e41910d8000240e03c030651a600009020051dc030658000240801519000196001180200503c1a065800024081406700c196000090200503c0345d8000240821c0f0643f6000090145b00c1910d800024080a80f00c106000090200f00c7e0c980002408014f200c106000090200500c103e1800024080380f00ccd6
  | 6, 1, 3 => 0x947805060030658000240800c6125c326000083301c00c19099800024080140f474196000090200c03c4e06580002002014030809760000503c03064430998000240821c0f00c106000091240503c030818000840503c030642660000902005148030f18000240503c03408436000f90200503c200fd800024080140f00cc86000094700e060030658000240503c03118436
  | 6, 1, 4 => 0x91b80e03c03081800024080dc0f0d8196000090200516c190fd8002c00203c03064326000090200503c194818000201d03c1c00c196000092480801400041800024080380f15c196000093008703c130658000200503c034091f60001f0200500c1925d800024080140f0d8616000082bc0503c03081800024120140f00c1960000902003334970c9800024080bc0e03c036
  | 6, 1, 5 => 0x94880503c03065800024080147700c206000090200529003041800024fa0140f2800360000903c030643210d800024080140f0e4106000090840f00c190c98000200503c190fc266000090200516c03041800024080140f4083f6000093e80801400041800024080140f000476000090200503c460fd800024080144a00c196000020140f00c29065800024084840f1cc196
  | 6, 1, 6 => 0x947005060030658000240800c1925c7c6000090b00503c190fd800024084a00500019600000024080145b1814000240801424000196000090212700c1949980002408014030349760000939c0500c190c5800024080140f00ccd600009020cc014000658000140f00c2010c266000090212501400065800024080140f00d246000090212303c030658000200503c03040266
  | 6, 1, 7 => 0x90200f0643f0c98000f8210300f00c1960000902005148031858000240503c030f4436000090140f0644510d800024080bc0503c036000090200503c614ad800020d703c03358266000080140f00c2d0998003282c0142b00c196000090b00503c03041800024081580f000196000090200503c6d185800024080140f4a8036000c00140f04c190998000240803c03359296
  | 6, 1, 8 => 0xca0202b00c190c98000240833c73064976000090e00503c190fd8000240803c030403260012e0200503c0306580002408014c600c976000080140f0803f099800024080140f24048600008014de00019099800024080140f0cc03600009020054b4030658004b0080142b00c196000080140f00c5d09980002408014191152b6000090380f00c190c58000f80c03c03064436
  | 6, 1, 9 => 0x93000f04c190c98000240e0ac1800c19600009020cc0140008180002408014b900c106000090e80503c030658000540503c03064436000090e00503c03041800024e701418000196001010205003c1a06580002408014030000d6000f10140f00c194c58000240503c03314436001300200503c03081800024080140f4bc1960000903c030803210d800024080140f15c196
  | 6, 1, 10 => 0x91240503c90065800024080140f0008b6000094d00e03c030658000200503c03064a16000090200500c194cd8000200e00c1925c2660003e0200c03c190fd800024080dc0f00c206000090200500c10371800024050001925c436000090200519c0313d800024080140f0f43f6000080142b000190998000213203c03064266000090200e0600006580037c080140f068196
  | 6, 1, 11 => 0x90200503cc50fd800024080148600c616000090140f0403f10d8000240803c200fc326000090202a00c1925d800024080940f00c2060003e0200c03c03041800024053681925c43600009020de000190c9800021280142b00c196000090204b03c000658000240e03c18000196000090200f00c5d0c9800024080140f00d356000090200503c101158003e40902005000106
  | 6, 1, 12 => 0x80740503c031218000240503c0311c436000f90200500c2025d800024081400f000196000150200503c03041800024c00140f04c3d6000090200519c031858000240e03ca000c196000090200503c034e18000240821c030649760009e020050ac000658000200f00c610c826600009020054dc03065800054080140f0643f600009020054d8000658000240803800064106
  | 6, 1, 13 => 0x91500503c0306580002408014030653b6000090200e03c36065800300150140f04c196000090200503c194e980000009020051b41050003e0200c03c03175800024080140004097600009020054e403065800024080140f0004860000939c05060031f98000240835c05000106000090202b000190c9800024080780f00c206000090209c01400065800024210300f00c196
  | 6, 1, 14 => 0x90200503d3d0658000240812405000196000090200500d0225d8000240801403118976000f10140f00c2010d8000240801439064976000090200503d3c0fd800020020140f00cc56000090200506000065800024080140f1d47e6000000080e03c030814000200203c03080326000090142400c1910d80002408014da0409760000930008014000418000240503ccb180436
  | 6, 1, 15 => 0x90200550c000658000240801542000196000090200503d41065800024490140f0001960000803c030647c0998000240801540000196000091580e03c030658004fc080140f068196000080140f00c0d099800024053c800064436000091580f00c1910d800074490140f00c1960001f0200f00c190c98000200500c1925c266000090200503c470fd800024080140f00d3e6
  | 6, 2, 0 => 0x1010200503c1a13d800108080140f00c616000080140f318030998000240801400065466000000201d01400065400024080140f0003c60000951408014000418003e8420140f00c236000090200503cc60e58000242c014030649760000902005090190fd8000240801400040266000090200521813065800020740140f00c206000090200503c035118000240801477138196
  | 6, 2, 1 => 0x90200f00c0d0c9800024080380f0006160000902003064970c98000240801418000206000091b80e03c00065800025490141800c196000090200503d48065800024080154700c196000090205603c190fd800024080380f1b4196000090212801403041800024080140f24061600000008051480306540002408014030004660000833c0f1cc19099800024080142400c106
  | 6, 2, 2 => 0x902005060031f9800024080140f3d4106000090140f00c8b10d8000200c03c030654b60009e02408014000418000245603c03080436000090e00500c1925d8000240e03c030654a6000090200503ccb0e58000200500c2025c266000090205603c03041800024080140f0d8196000090200e1480306580002408014de000476000090140f1d41910d800024080380f0652b6
  | 6, 2, 3 => 0x90200f318030c98000202a03c030642660000939c05060030418005340902005000106000090200505003065800024120140f000196000090200e03c03081800024e7014180643f6001010200503c1a1858000140f0001910c266000080380f00d02099800108080940f00c196000080140f00c5a099800024085300f00c196000090200503c290f18000240801477000196
  | 6, 2, 4 => 0x90200503c750418000240503c031204360000902003080970c98000240e03c180643f6000090200503c8b0fd800024080381800c1060000821c0f00c1909980002408038d100c106000090200503c0013d800024050643f25c4360003e0200c00c1925d800024dd0380f00c196000090200500c3d25d800024080140f13861600009020050644525d8000245003c03064436
  | 6, 2, 5 => 0x90200503c6d065800024080154f00c196000083301d014000658000240f000190c8436000090200503c3908d8000201d0140f00c616000ca020050ac0322d8000240e03c1800c106000090200e218030658000540801403064976000090200516c00041800024080140f0d8206000090200503d4e065800024080140331497600009020cc070031218000240500c1025c436
  | 6, 2, 6 => 0x90200554c030658000240854805000196000090200500c19545800024080140f000cd60000902005148030658000240503c03065506000090200503c194ad800024081400f0643f6000090200e19c03065800024080140f00061600009020370ac0306580005c080140f00c196000080140f00010099800024080380f00ce06000093e80503c0008d8000240823c0f00c196
  | 6, 2, 7 => 0x933049070030658002c0020140f00c3c6000080140f00d02099800025560140f00c196000080140f00c46099800024080dc0f00019600009020050403f25d800024080140f1203f6000080140f0e41909980002408014030647f6000090200503cda3358000200516c03064266000090200503cda185800024081400f00c106000090200f00c19555800021540140f00c196
  | 6, 2, 8 => 0x90200f000100c9800024080140311c976000090140f00c3c10d800024080145200c066000090200503d4e081800020050ac03065596001010240801400041800024082040e03c036000090202503c00065800024080140f560036000000240803800041400024080140f0a4616000090200503c1955d8003e40803c0308032600009014030001010d8000240803c03184a96
  | 6, 2, 9 => 0x91240503c190fd800024080145200c206000090205b00c190c98000240821c0f00c3d6000090200503c204ad8000240e03c03184436000090200503c035798000b00503c03064266000095740f00c1910d800024080155c00c196000090200503d5b065800024080140f1b4206000090b06f03c03065800024080141800c106000020140f068130658000245603c030655a6
  | 6, 2, 10 => 0x9020053446d0418000240803c03408326000090147700c1910d800024920141800c196000090200f00c460c9800024210147700c196000090200532c6025d80002408014000403f6000090200f0e4190c98000200503c0340820600009020052180306580002408015110403f600009020051dc0b065800024053c803040436000090201e03c0006580057c080140f00c196
  | 6, 2, 11 => 0x90200503d630658000240815803064976000000200c1dc030654000e00503c03064266000090200503c3c0fd8000241f0141800c196000150208703c03065800024085880f00c196001610200503c03065800024080146700c196000090200503c03581800024080140f00ce06000090080e03c031858000200f00c190c8266000091240503c0304180039c1f0141800c196
  | 6, 2, 12 => 0x90200503c035918000000902005000105000091b80e03c030418000242c03c03064326000090140f00c4f10d800278080140f068196000000540503c13065400024080380f1843f60000902005000190c58000246e0380f0643f6000094600503c13065800024080380f240196000080dc0f0ac0306580007c080140f1d4196000090200500c0011d800108080380f00c196
  | 6, 2, 13 => 0x90200503c035a1800024380140f068196000090200503c0359d800025660140f00c196001010200e03c1a065800024080147700c1060000902005218030818000140f0643f10c266000b00080503c031858000200503c030f426600042020d70140f00d8000200503c19114266000090200503c8206580002408014770643f6000090200559403041800024082040503c036
  | 6, 2, 14 => 0x902005090cb00d800024083301c00c61600009020051d41925d800024080146700c2060000902005218031958000240503c03184436000090201e03c031f98000200503c03314266000090140f00c195a98000252303c03064436000090840503c031858000243803c03064326000020380f00c1a0658000140f00c1010c26600009020055a4030658000200f00c200c8266
  | 6, 2, 15 => 0x90200f00c3d0c98000240803c19114326000091580f0001910d8000240503d6e0656d6000080140006497099800024080140f00ced6000090dc0f00c1910d8000200503c035b02660016b0200503c030658000240e06003064976000090200500c8b25d800024080140f13c3f6000090140f00ccd10d800020020140f00c3c600009330050001910d800024080380f138196
  | 6, 3, 0 => 0x90205000c1925d8000200503c100fc266000093e80503c230fd800024080140f240196000090200503c035bd800020053681925c2660000902005090280658000240f0643f0c8436000420200503c030658000201d0380f00c196000090940f00c1910d8000080503c1800c206000fb0080503c03065800024760140f00c1960001f0200506003065800024080147700c5d6
  | 6, 3, 1 => 0x90200500c4825d800328080142b00c616000090140f00d7410d800024080142b0d81960000902125014000418000540803c0306432600009020055cc00065800025720140f065716000090200503ccd0fd8000240803c03314326000090200503c195c1800024080380f0001960001f0140f060030658000240f00c100c8436000090200503c610fd8000000902005050035
  | 6, 3, 2 => 0x90200e03c2906580002408014cb16c606000090203703c03041800024080001925c326001010200503c1a06580002408014035d897600009020050900308d8000241e03c03064436000080140f00c47099800024080dc0f0643f6000000080503c290654000240e06003000196000090200500c195d5800024080140304045600009020cc01400041800024080380f368196
  | 6, 3, 3 => 0x90200503d790658000240803c100fc326000080140f32c6009980002408014240e4196000090202503c03041800024080700306509600009020da064970c9800024080140f138196000090200506003035800024080380f00ce56000090200503c195e1800024c00140f04c616000090141800c195dd800020380140f068196000ca020370ac03065800024080940f0643f6
  | 6, 3, 4 => 0x80740503c030658000240803c0311c326000081580f00c19099800024080140f5957b6000090201e03c190fd8000240f060030647c6000090200500c00121800024080380f000206000090200500c192fd8000244901403064976000090200537800185800024080140f240206000080142400c19099800054080140f00c3d6000095e80503c03065800108080140f00c206
  | 6, 3, 5 => 0x2408014000354000240e03c03065316000090200e00c6125d800024080140f368196000091b80e00c1925d8000240803ccb18032600009020c70380f00180002408014030657e600009020050ac00185800404080140f068206000090200503c0006580002408014030f0976000080140f00c195f58005f0080140f00c196000090200e03c031f9800024080780f00c106
  | 6, 3, 6 => 0x90200500c100c5800024080140f0a4196000020140f00c196098000240506000064436000170200503c000658000244901403000196000090208f03c00065800024080140f6043f6000090200f00c192a5800024081d00f1cc196000090200e00ccd25d8000240809003064326000090218003c190fd800024080140f138206000090200503c035fd80039c0506003064266
  | 6, 3, 7 => 0xe03c1800c1909980007c080140f00c616000080140f00c8b0998000240201418000196000092480503c130658002c0020380f00c19600009020054741925d800014030649710c266000080140f1d419099800024080140f00ce56000095140506003065800614080140f00c196000090140e060000658000240801452000196001840200503c03065800024080140f60c196
  | 6, 3, 8 => 0x939c1800c190c980002408014520a419600009020050001944d800024084700e000196000090200500c4f25d800024080140f000206000090380f00c1910d8000200503c03418266000092480503c16065800024210380f00c196000090200503c036198000240833005064456001010200519c1a0658000240500019040436000080140f001020998000201d0140f00c206
  | 6, 3, 9 => 0x900c1925c3210d8000240803c75064326000090200503d8b00d80002005464030658a6000091580f0643f10d8000240803c03080a96000090200506000041800020050643f25c266000090200503c0362580002408014d100010600009021880380f00d800024020380f00c196000090b00503c0322d8000205003c03064266000090200503cda081800025870140f00c196
  | 6, 3, 10 => 0x90200503c5b1818000240801486000196000090200500c6125d800024080158e00c196000090200f00c8b0c98000245603c03040436000090200503d8d0658000240503c3606443600009020c70140f001800024080140f2641960000801403040970998000200503c03120266000093e80500c2325d8000258c0380f00c196000090200503c29081800024080a80f00c3c6
  | 6, 3, 11 => 0x90200e03c030418000200503d91065906000090200519c000658000200503c034302660001f0201e03c030658000200503c030658f6000090200f00c611f1800024080380f00c9d6000095300f00c1910d800024080140f000e060000902005060031198000200f000190c8266000090200e03c190fd8000240801540000106000090200500ccd25d8000249201418000196
  | 6, 3, 12 => 0x490140f00c19099800024381400f00c196000090200503c0b065800024080140f065966000090219503c19651800024080643f25c326000090202500c1925d800025930140f04c196000090219203c030658000240801400064476000020142b060030658002c0020140f00c196000090205003c1a0658000240e03c03080436000090203700c1925d800328080382b00c196
  | 6, 3, 13 => 0xca020050ac36065800024080140f0d8106000090140f00c196618000240801565000106000090211c01400065800024080140f00cff6000093e8410140f00d8000240800c1025c326000090140f00c1910d8000200500c00040266000090200f00c480c98000240833c0f1cc616000093000e03c13065800024210140f00c196001340140f00c1965d800024020380f00c206
  | 6, 3, 14 => 0x90140f0652b10d8000240503c0018443600009008c70380f00d8000000902005000465000090140f1b41910d800024080140f01c196000090200e03c200fd8000240807803064976000080140f00c3c09980002408038de000196000090200503c0366d800024080380f00c5d6000090200503d9a0658000200503c03081996000b00080514803065800024c70380f00c436
  | 6, 3, 15 => 0x90200e0ac000658000140f00d0210c2660000900805148030658000240800c00040326000080147700c19099800024080141a0001060000801519000190998000240807405000196000090202a03c031858000244903c03064326000090200503c190fd80002408014034d4976000b00080503c030818000200e03c03184266000090145200c1910d8001b80e03c03064266
  | 6, 4, 0 => 0x9020050601911580002408014034e097600009020cc070030818000240503c03080436000090208703c03185800024053c8030651a60003b0200503c030658000200503c03064646000ca020050ac03065800024210140f00c2060000902005294030658000208e0140f00c1960000902005148070658000201d0140f24019600009020c70380f0fd800278080140f044196
  | 6, 4, 1 => 0x90141800c1010d8000200503c0313c266000093000503c130658000240534403040436000090200503c6d041800020020380f00c2060000902005148190fd800025930380f00c1960000902127014000658003280801403064446000090200503d9e065800024080140f6743f6000090200f00c3c0c9800024080159c000196000091b80801400041800108080140f000196
  | 6, 4, 2 => 0x90200516c0318580002408014de0001960000900805060030418000240836c0f00c196000090148600c1910d800024081dc030643260000967c0503c030658000200503d020fc2660000931c0503c0310d80007c080380f00c1960000902005000101158000240801419040456000090140e06003041800024080140f00c2d6000090200514803041800024080140f0412b6
  | 6, 4, 3 => 0x8330050001909980002408014034f8976000090200500ccd40d800328080142b00c206000080140f00c6109980002408015a2064976000090146700c1910d8000240e2440f00c196000fa0140f00c23099800024080140f0e4616000090140f00ce010d80003c030643210c266000090200503da1065800024080140f0803f6000093e80503c3908d800024080140f00da06
  | 6, 4, 4 => 0x93000503c130818000002c0142b00c19500009020c70140f0fd8000203703c03064266000080080514803065800024080140006448600009020050ac00065800024080140f29c196000090200f00c4f0c980068c020380f00c19600009020052ac0306580002408014180403f60000902005344100fd8000245600c1925c436000090209c070030658000200503c03334266
  | 6, 4, 5 => 0x80940f00c190998000240e03c9500c1960000902005000100c98000240803c03065a66000096940503c030658000242c0140f00c616000090200e03c030358000201d0140f000196000090200500d4425d8000240803c03065a46000090e00503c0313d8000f8080307700c196000090200e00c1925d8000000901400040435000090202503c3906580002408014860643f6
  | 6, 4, 6 => 0x80140c0ac000658000200f00c100c8266000080080503c03081800024fa03c0308c32600009020053780008180002408014670643f6000080140f00c2065d800024e7014181d4196000090200521803041800025a80140f00c196000090200503ce00fd8000080503c5200c1960000902005000191118000200f0643f0c8266000090200503da7065808008050ac03000197
  | 6, 4, 7 => 0x906c0503c03065800024380140f00c6160000930005218130658000244903c1c00c19600009020050d81925d80007c080140f00c196000090200f00ccd0c98000240833000064326000096ac0503c03065800024fa0200516c036000090200519c030418000242c0dc0f00c19600009021aa00c1925d8000240803c031843260003e0240801400041800024080140f6a4196
  | 6, 4, 8 => 0x1340380f00c190998000240803803080976000000201d07003065400020050dc2b00c196000090200503cae00d800024080140f6bdae600009020050ac00081800024080140f000e560011e0080503c030658000240801403065ad600009020052ac03081800024080380f14c196000090200e03cc600d8000240503c03065ac6000090200f000192a58000201e03c03064266
  | 6, 4, 9 => 0x90200500c1925d800024080140f6c4196000090380f0001910d8002c00902005000106000090140f1843f10d800024080380f00c586000093740e00c1925d8000f8080300f00c616001a30080503c03065800024083301c24019600000024080140011d4000240503c90064436000090200503c6111580002408015b000c196000420140f00c1910d80002408014cb000106
  | 6, 4, 10 => 0x9020056d000065800025b30140f00c19600009020051cc00041800024080140f62c0060000939c08014000418004040503c1a064436000380140f00c1a065800024082f00f1cc196000090080e03c000658000240831c0e00c9760001f0200503c03081800054080140f00c616000090200503c001f9800024080307700c196000080140f00c196c98000209c0300f00c196
  | 6, 4, 11 => 0x902005000cd25d800024080140f065b96000090140f1381910d800024080140f6e019600009020050652b25d8003e4080380f00c206000090840503c4e0658000240801400184976000090200503db706580002408014181d4196000090200503db606580002408015b500c196000420200503c190fd800024080146d06497600009020053181400d800024150140f04c196
  | 6, 4, 12 => 0x90380f00c1924d8000240803c73065ba60000902005070000418002c0020140f00019600149020050ac030658000200500d0225c266000090200503cb5065800024080380f000106000090200e03c5f00d80002408014da33497600008014180001909980002408014da184976000090200503c53065800024080140f318036000090200503c90041800108080140f00c106
  | 6, 4, 13 => 0x80140006410099800024210140f000196000090200f00c201f1800024080140f00c5a6001010200503c1a041800024080380f0e4196000090200e16c03065800020cc0741c00c196000090381800c190418000740503c03064436001010200503c1922980002408015bc00019600009020050300004180002408014030809760005603c03064430998000240801403065bb6
  | 6, 4, 14 => 0x90200503c4e0418000240503cda064436000020380f0ac030658002c0020140f0a4196000090140f00c191018000240803c03065bf6000090200503c130f580002408014000652b6000090200503c036f98000200e03c0306426600009020cc0700006580002408015110652b600009021bd03c030658000240503c00064436000090200e03c03409800024080380f00c466
  | 6, 4, 15 => 0x80140f52019099800024490140f00c486001c00200503c030658000240833c0f1cc2060000902005090031858002c00503c03064936000090200503c280658000240f00c192a443600009020d70140f0e5800024fa0142400c236000000240e0600006540002408060000643260000002408014101154000240831c0500c976000090380f290030658000240801403058106
  | 6, 5, 0 => 0x902000064100c9800024020140f0a4196000090205603c031858000201d0140f00c106000080140f0d8190998000240503c03394436000090b00e03c0306580002408015c10643f6000093000503c1928d800024080140f2d4206000090200500ce025d8000200c03c7700c196000150200503c130658000201d0140f0643f60000800c1925c320998000240503c29064436
  | 6, 5, 1 => 0x90e00e03c030658000000902005000485000090200503cbd0658000200e03c03080266000090202509003065800024081a00f00c106000090140f0002010d800328080142b000196000080740503c03135800024080140f1385d6000090200503c00041800024080140f17c036000080140f00c590998000249a0380f00c196000092a00e03c03065800024080a85200c196
  | 6, 5, 2 => 0x90200503c29041800024080140f00d026000090200503ce50fd800024080140f0e4196000090200f00c102a58000240503c031f84360000939c0506003185800024080a80f00c206000090200503cb7065800024080145b00c196000090200516c031818000240503c13065c26000150200503c0320d8000242c0140f0d8196000090200503cda0418000240803c190fca96
  | 6, 5, 3 => 0x90200503c00175800024080380f00c3d60000831c0e03c03099800024080380f06445600009014031849710d800024080140f1d4616001c40200503c030658000200503c0306455600009020d703c00359800024080140f5946060000951405060030418000240821c0f00c206000090200f0d8190c98000240e2e40f00c196000090200503dc30658000200503c03064266
  | 6, 5, 4 => 0x80140f0652b099800024080380f00cc56000080140f0006109980002408015c600c196000090380f00c1010d800024087140503c03600009020bc03cbb0658000000912405000195000080140f1b4190998000240e03c1800c616000090200500011041800024080140f064ba6000090380f0643f10d8000240503c03064b1600009014033349710d800024081400f00c4f6
  | 6, 5, 5 => 0x90080e03c03041800024081c40f000196000080080503c290658001080801403064976000090200503c1400d8000240821c8600c196000090203703c0322d80002408015c900c196000150200e03c03065800024020380f0643f6000020140f00c130818000200514803064266000090140f00dc871d800024080140f1f83f60000902005000bb0418000242c0140f00c196
  | 6, 5, 6 => 0x90200e3681925d800024080140f00dcd600009021cc03c03065800024380140f00c196000080140f00c2009980002408014cd0fc976000093301c00c1910d800024080380006497600009020051843f25d800024e70781800c196000090200503c39081800024080140f72c1960000902005728030658000240801490064976000090205003c03185800024080145b00c206
  | 6, 5, 7 => 0x90200503c60749800744080140f065d06000090205200c190c98000200506003040266000090200f0652b0c98000240803c0018432600101020050681925d8000200534403040266000080140f00c1973d8002c0020140f0643f6000080080503c00081800024080780f1d4196000090200f1b4190c9800024080380f0403f6000087380503c030658000240833005000486
  | 6, 5, 8 => 0x90200e03c0311d8000240801403041d56000080148600c190998007500801403064e16000090840503c190fd80002408015c900c20600009020051381925d8000200503c1a065d360000831c0503c03099800024080140f06445600009020bc0140004180032809020050001060000902005244000658000242c0140f00c206000b00080503c0304180007c080140f000196
  | 6, 5, 9 => 0x230080140f00c196000090140f00c1010d8000240803c03080326000091240503c0318580002408014031b4106000090840503c030418000240503c03234436000080140f00ce00998000240801403065d86000090200503c0375d8000240801579064976000090200575803041800024083301c0643f60000803c03408320998000240503c190fc436
  | 7, 0, 0 => 0x2408014000649760003e024080140f00c107000080140c03c2b00c19700009020057640f00c197000090200503c0304c207000b00240503c0306443700009020053780f00c207000090200506003000197000090200503c030659970003e024080140f0643f7000090200503c0306444700000054080140f00c196000090140f32c03064437000090200503c0304032700000024080140f00cc56001d1024080140f0643f7
  | 7, 0, 1 => 0xb0024080140f0643f7000090200e03c0306443700009524080140f00c197000090200503c2b00c207000090200503ccb0643f7000080140f00c19358267000090140f00c7306443700000024080140f0403f60000939c0503c03064437000090200500c000641070000002408014da064976000090200503c0376c197000b0024020140f00c197000090200503c190fdd0700009768080140f00c19700009020cc03c03064327
  | 7, 0, 2 => 0x90140c03c03064437000090140f07003064437000090200503c030d8197000090200503c002ec197000090200e03c0306461700009020020380f00c197000b0024080140f00c107000090200500c1a06497700009020057740f00c197000090140f00c1908c43700000024080140f00c4760003e024080140f00c5d7000090200503c00044197000f9024080140f00c617001dc024080140f00c197000090200503ccb00c107
  | 7, 0, 3 => 0x90200503c0333497700000024081580f00c196000ca024080142b00c197000090200503c1908c3f7000090200503c0318497700009020056d00f00c19700009020d70140f00c617000090200503c031cc10700000024080142400c1960000939c080140f00c107000090200503c03065317000091b8080140306497700000024080140f32c606000090200503c730643f70000939c080140f0643f7000090200f00c190c9de7
  | 7, 0, 4 => 0x90200503c0306443700009020210140f00c197000090200503c1c00c10700009020bc0140f000197000ca024080140f000197000090200503c03065e0700009360080140f00c19700009020050300f0643f7000080140f06003064267000091580503c03064437000090200503c1c0643f700101024081400f00c197000090200577c0f00c19700008014d103c0306426700009300080140f00c617000b0020020140f00c197
  | 7, 0, 5 => 0x90200503c030652b7000090200503c0300061700009020cc03c1c00c197000090200503c03784197000090200503c030654b700009020020140f00c197000090200503c031b4197000080140f00c19040267000090200503c03065977000090200503dd600c19700000024e70141800c196000093e8080380f00c197000090200503c03065d5700009020056f00f00c19700009020050300f00c107000df024080140f00c197
  | 7, 0, 6 => 0x200503c00064266000090140f5b80306443700009788080140f00c197000000240e03c1800c196000090200f06003064327000090200503c000657b700000024080140f00c8b600009020d103c03064327000090200500c1925c327000090200503c0318426700009630080140f00c197000093e80835c0503c037000000240500c1925c43600000024080140f1d419600009020cf0140f000197000090200503c03334197
  | 7, 0, 7 => 0x90200f00c190c9e3700000024080140304097600000024080140f00c48600009300080140f04c19700009020020140f00c207000e707c080140f00c19700009248080140f00c197000ca0200503c2b00c1970000002408014190fc976000090200503c03064a3700009020050380f00c20700000024081400f00c196000090200f00c19040327000090200503c0308043700009360080140f00c2070003e0240801403064977
  | 7, 0, 8 => 0x24490140f00c1960000939c0801403064977000090200503c03184e07000090200503c1300019700009020053780f000197000090200503c130646070006e0200503c03064267000f9024080380f00c197000b002408014030649770013f024080140f00c197000000240803c0006432600009021e40140f00c197000080140f00c1a0642670000907c080140f00c197000090200532c03064977000093e8080140f00c197
  | 7, 0, 9 => 0x90200e03c03064977000090200500c1908c97700000024080140f00c3c6000090200503c2b00019700009020d70380f00c197000093e8080140f00c207000090200f00c1a064327000090200503de700c197000090200503c030656d700009021e60140f00c19700009021e50140f00c197000ca0240503c0306443700101024080140f00c4f7000000240801403000106000090200503c00058197000090200500c73064977
  | 7, 0, 10 => 0x9020052440f00c197000b0024080a80f00c197000000140f00c1910c266000ca024080140f0643f700000024080147700c19600009020cc0140f00c48700009300080380f00c19700101024080140f00c6170000902005030030649770000933c0503c0306443700009020050700306497700000024080380f00c616000d3024080140f00c197000000246e0380f00c196000091b80803c030643270000964c080140f00c197
  | 7, 0, 11 => 0x90200503c03065777000090200e03c0306426700009330490140f00c19700000024080140f00c4f60003e0200503c0306426700009020cf0140f0643f7000097a4080140f00c197000090200e03c03000197000090200503c031843f7000090200e03c0306460700009020410140f00c197000090200503c03240197000080140f00c190c8267000f9024080140f00c19700009021e80140f00c197000ca024080140f00c107
  | 7, 0, 12 => 0x24080140f00c616000090200503c03138197000000200503c0304026600000024fa0140f00c236000090200503c03064977000000240f00c190c8436000090200532c5b00c19700009020ec0140f00c197000000200503c190fc26600009020d70140f00c197000090200503c9500c197001010200503c0306819700009020d70140f00c607001eb024080140f00c197001ea024080140f00c19700009020cf0140f00c107
  | 7, 0, 13 => 0x240803c190fc32600000024080940f00c196000090080503c0304c197000090200500c1925d26700000024080dc0f00c196000090200e03c03064207000090200503c03064e17000b00200503c030642670003e0240803c03064327000090140f00c1306443700009014de03c03064437000f9024080140f00c20700000024080140f00ccd600000024083300500019600009300080140f00c197000080140f32c03064267
  | 7, 0, 14 => 0x9020053780f0643f7000090200503c03064267000090200f32c03064327000090200503c03080977000090200503c0006443700009020c70380f00c197000093740801403064977000000240803c03040326000090140f0ac0306443700009020d70140f00c207000080140f00c73064267000fa108080140f00c197000090200503c03000197000e70200503c0306426700009020054440f00c197001340200503c03064267
  | 7, 0, 15 => 0x9021210140f00c197000090200503c030a4197000090200503c0006461700009020020140f000197000090200503c0304c10700000024080780f00c196000080140f00c1908c26700009020053780f00c107000b00240803c0306432700009300080140f00c20700009514080140f00c19700009020050380f000197000080140f6440306426700009020053b80f00c197000090200503c130643f7000090200503cda00c197
  | 7, 1, 0 => 0x90200503c03184e5700009300080148600c197000090200503c03000207000090200503c2b00c10700009020053dc0f00c197000080140f00d02064267000090200546c0f00c1970000939c0803c03064327000090200503c1a1cc19700009020cc0140f00c617000090200503c2b0643f70009e024080140f00c197000080140c03c0306426700009020053c80f00c197000090200503c03064f87000080140f07003064267
  | 7, 1, 1 => 0x90200503c5b00c197000093e8080140f00019700009020c70140f00c197000097bc080140f00c19700009021ee0140f00c197001d4024080140306497700009248080140f000197000090200506003064107000090200503c03064937000090200f00c1908c32700009021ed0140f00c197000ca0240801403064977000090200503c030802670014d024080140f00c19700101024080380f00c197000090200503dec00c197
  | 7, 1, 2 => 0x90200503c03065717000090200503c0306509700009054080140f00c197000090202c0140f00c197000000245603c03064436000000200500c1925c266000090200503c03064a970000002408014180001960003e024080300f00c197000090200503c03065907000090200503ca400c197000090140f00c1910d317000090200503c03064e07000080080503c2b00c197000090200e03c030643f700009020cf01403064977
  | 7, 1, 3 => 0x1f3024080140f00c197000f1024080140f00c197000090140f00c19184437000090080503c03064437000090212701403064977001f2024080140f00c197000090140e03c0306443700009020380140f00c19700009021950140f00c19700101024080140f00c19700000024080380f00c19600009268080140f00c19700009020a80140f00c19700000024080140006410600009021f10140f00c197000090200503c03185f07
  | 7, 1, 4 => 0x90200503c030658a7000090200503c0304043700000024080380f00c206000f9024080140f00019700009020050380f0643f7000090200503c1800c61700009020053440f00c617000090200503c190fc437000090200503c03064dc7000090200500c13064977000090200537803064977000090200503c030643f700000024080140f0d819600009020052e40f00c19700009008050380f00c197000000240800c1925c326
  | 7, 1, 5 => 0xca0200503c03064267000090200503cc600c13700009020054540f00c197000090200503c2b00c0d700000024080140f00c196000090200503c0372019700009020050ac03064977000090200f00c190c913700009020020140f00c107000093000503c0304c197000090200503df400c197000090200503c190fd2b700009020050380f00c107000090200503c191843f700009020020140f0643f700101024080140f00c207
  | 7, 1, 6 => 0x24080145200c19600009300080140f000197000090200503c190fd94700000024080140f0652b600000024080140f000616000090200503c03065c2700000024080140f1b4196000090200503c00064977000090200503c030803f700009020054640f00c19700009020053780300019700009020d70140f000197000000240831c0e03c036001f5024080140f00c197000093e80503c0306443700009020cc0380f00c197
  | 7, 1, 7 => 0x90200503c00064607000093e8080140f00c107000090140f00c1910d6d700000024080140f00c206000ca0240803c03064327000000200503c03408266000093e8080140f0643f700009021f70140f00c1970000939c080140f1d419700009020050ac030001970012c024080140f00c197000ca0242c0140f00c1970000833c0503c03064267000090200503df600c197000090200503cda06497700101024080146700c197
  | 7, 1, 8 => 0x200f00c190c8266000090200503c03064e57000090140f00c1910d5a700009021280140f00c19700000024080148600c196000091b8080140f00c617000090200503c2400c197000000240831c0503c03600009020cc0140f00c19700009020cf03c0306432700009021250140f00c197000090200503c0006426700000024080141800c106000090200503c190fdae70000002408014d100c106000090200503c03068617
  | 7, 1, 9 => 0x90200503c03065de7000090200500c1925c437001f8024080140f00c1970000000009020050001050000939c0503c1800c197000090200503c00064207000080140f00c130642670000939c080141800c1970003e024080147700c19700008014de03c03064267000f90240503c030644370009e024080140f00019700000024080146700c196000090140f00c1910dc7700009021f70140f00c20700000024080140f00ce06
  | 7, 1, 10 => 0x90200503c03185f97000090200503c1a04c197000f9024080140f00c107000000240503c03184436000090200500ccd064977000090200500c19184977000090200201403064977000090140f00c1925c437000f9024080140f0643f7000080140f0ac03064267000090200e03c1800c197000090200e3440f00c1970000935c0503c0306443700009020050380306497700009020cc0140f00c207000b0024080140f00c3c7
  | 7, 1, 11 => 0x24080140f240196000090209c0140f00c197000090200503c190fc97700000108080140f00c19600009020d70140f0643f70003e024080140f00c617000097e8080140f00c197000090200503d3600c197000090200e03c0306410700009020cf03c031cc197000090200503c03184327000090200f00c13064327000090200503c03065f0700009020de03c0306432700009020af0140f00c197000093000503c03064437
  | 7, 1, 12 => 0x404080140f068196000090200503c1800c19700009020053440f00c197000090200503ccb00c617000093e8080140306497700009300080140f00c107000090140f00c1910c26700101024080140f00019700009300080140f0643f7000090200503c0304097700000024080380f00019600000024080140f1843f6000090140f00c00064437000090140f00c1918043700009020d70140f00c107000090200f0ac03064327
  | 7, 1, 13 => 0x939c080140f00c617000090140f00c1908043700009020055080f00c197000090200503c190fc267000090200503c03000107000090200e03c0306819700009020053440f1b4197000090200503d4000c19700000024080140f138196000090200503c000643f7000090200503c191803f700009020054440f0643f700009014f203c0306443700009020490140f00c197000b0024080140f00c617000080140f00c190991f7
  | 7, 1, 14 => 0x93ec080140f00c19700009020cc0140f24019700009020053440f00c207000ca024080140f00c8b7000090200503c030e4197000090200503c03065467000000201d0140f00c196000090200503c03065e3700009514080140f00c107000091b8080380f00c197000090200503c036bc197000090200503c03040267000094c0080140f00c197000090200503c031cc617001fb024080140f00c197000090200550c0f00c197
  | 7, 1, 15 => 0x80140f00c1909997700009020057f80f00c197000090200503dfd00c19700009020057f00f00c197000080140e03c03064267000090200503c7700c197000090200503c190803f700009020050300f00c61700000024080140f368196000090200503c1c00c617000080140f00c1910c26700009020053780f00c477000090200503d6500c197000093e8080140f32c03700000024080140f000196000090200503c1800c207
  | 7, 2, 0 => 0x1010240503c0306443700000024080140f000206000000240e03c03064436000090200f00c190c843700200024080140f00c197000090200503c03068197000090200503c03065597000f902408014030649770014d024080140f00c1070000939c080780f00c19700000024080140f00ce5600000024080140f0a4196000097fc080140f00c197000080140f00c19184267000080080503c03064267000000240803c03064a96
  | 7, 2, 1 => 0x90200503c03065d27000093e8080140f0e4197000f10240503c030644370003e024080380f00c197000090200503c030651a700009020d701403064977000090200503dfd00c207000090200f00c1918432700000024020380f00c196000090200203c03064327000083301d0140f00c19700009020057f00f00c20700000024080140f00c7e6000080080503c03064207000091b8080140f00c197000093e8080140f00c237
  | 7, 2, 2 => 0x9020740140f00c19700000024080380f00c106000090200500c1925ce1700009021950140f0643f700101024080140f0643f7000090200503c0306820700000024080380f0643f6000000240801403334976000093000801403064977000090140f00c190fc437000000240801403184976000fa0200503c0306426700009021520140f00c197000090200503c03064457000090200503c190fd71700009020cc0140f000197
  | 7, 2, 3 => 0x90200500c1925c26700000024083301c00c196000093e80803c03064327000000240503c03064436000090140f00dc806443700000024210140f00c196000090200500c00064977000090200500c19180977000b0024080380f00c19700201024080140f00c197000095c8080140f00c197000091b8080140f00c207000090200503c03065827000090200e03ccb00c197000002c0020140f00c19600101024080140f00c107
  | 7, 2, 4 => 0x24080140f00c106000090200500c190809770000980c080140f00c197000090200503c0306431700202024080140f00c19700000024080140f0643f6000090200e03c03064237000090200503c03065d07000090200500c1925cf87000090200503cc600c1970003e024080140f00c197000090200503c00064d670000939c080380f00c197001d1024080140f00c197000090200503c030403f7000090200536803064977
  | 7, 2, 5 => 0x240835c0f00cd66000093300503c03064437000090200503c03065297000ca024080dc0f00c1970003e024080140f00c20700000024c00140f04c19600009020050ac1800c197000b0024080140f00c197000090200503c03080327000ca024080140f00c617000090200503ccb00c197000093000821c0f00c197000090200503ccb00c607000f90200503c03064267000000240503c0308043600000328080142b00c196
  | 7, 2, 6 => 0xf90240803c03064327000080140f00c1925c267000b0024080145200c197000090200500c1925d03700000024080140f0803f6000090200503c03810197000083b00503c030642670000002408014de0001960000939c080140f00c1970000835c0503c03064267000090200503c1800019700000024080140f00c5d6000094d0080140f00c19700009020053440f00019700009020cf0140f00c617000090205603c03064437
  | 7, 2, 7 => 0x24080380306497600009021250140f00c1070000981c080140f00c197000090200503c031d4197000090200503d7300c19700000024080142b000196000b0024080140f00c20700009020cc0140f0643f700206024080140f00c19700009022050380f00c197000090200503c00064107000090200503ccb00c207000090200503ca000c197000c00200503c03064267000090200503d9100c197000000200503c03184266
  | 7, 2, 8 => 0x240803c03184326000090200503c03408267000093e8080142400c197000090200503c031cc207000090200503d6500019700000020020140f00c206000090200503c03065d370000939c080140f00c207000090140f00c19358437000090200f00c1925c327000080140f00c00064267000080140f00c19180267000090200503c0340819700009020d703c0306432700101024080140306497700009020cc0140f00c107
  | 7, 2, 9 => 0x9300080140f00c3d700009022050140f00c197000090200f00c00064327000090200f00c19180327000090200503c1a000197000090200503c193583f700009020050300f00c207000090200503c1c00c20700009820080140f00c197000090200500c1925cdc7000090200503c0304c61700009020053780f00c61700009020560140f00c197000090200500c190fc9770000007c080140f00c196000093000803c03064327
  | 7, 2, 10 => 0x90200503c5200c197000090200503d6e00c197000090140f06003064437000c0054080140f00c197000000240803c030647c600009014d103c03064437000090200503c030654a700000024080140f00c0d6001a3024080380f00c197000000240801403064976000091b8080140f000197000090200f00c190c8267000090200503c2b00c61700209024080140f00c197000080140f00c19080267000080140f00c19098eb7
  | 7, 2, 11 => 0x9020053440f0643f70003e024080140f13819700009020058280f00c197000090200503c03065137000090211c0380f00c197000000240833c0f1cc19600009374080140f00c197000090140f00c19040437000080140f00c19099907000090200f00c1908032700000024080140f318036000090200503c03044197000090080503c1800c197000ca024080380f00c197000090200503c00064457000090140e03c1800c197
  | 7, 2, 12 => 0x24080a80f00c19600009020cc01403064977000090200503c190403f7000090200503c8600c197001010200503c03064267001a3024080140f00c197000090200503c00064327000000200e03c03064266000000240503c00064436000090200503c1800c10700009020053440f00c10700009478080140f00c197000ca024080140f0d8197000000240801403080976000090200503c180643f700009020cf0380f00c197
  | 7, 2, 13 => 0x101024080140f068197000090200503e0c00c197001d4024080140f00c197000090140f00c1a064437000090200582c0f00c197000080140f00c190fc267000003e4080140f00c20600009020bc0140f00c197000ca024080140f00c197000090200f00c190c8a97000000240821c0f00c196000090200503c6700c197000090200503daf0643f70003e024080140f00019700009108080140f00c197000090200503d4000c107
  | 7, 2, 14 => 0xb0024080140f000197000090200e3780f00c19700000024080145b00c19600101024380140f00c197000090200503c03184437000091b80503c03064437000080140f00c190998a700009020cf0140f00c197000090220e0140f00c19700009020cc01403000197000090200503c03185e07000090200503ccb000197000090211c0140f00c197001010240803c03064327000090220d0140f00c19700000024080140f000106
  | 7, 2, 15 => 0x939c080140f000197000ca024080140f00c207000090200f00c190fc327000090200503c030648a7000090200503c1a0643f700009020020140f00c617000000200503c03064266000090200500c19358977000090140f00c1910d1a700000024080140f00d02600000024080140f00c466000090200503c03065ba700000024080140f0e419600009020050380f00c6170000983c080140f00c197000090200e03c0304c197
  | 7, 3, 0 => 0x9021270140f00c197024080080503c03000198000090200f00c190ca10700009020cf0140f00c207000090200503c0006423700009020056700f00c197000091b8080140f00c107000000242c0140f00c19600009020050ac1c00c197000091b8080140f0643f7000090200e03c2b00c197000b0024080140f0a4197000090200503c73000197000090200503c03068107000080151903c03064267000090201d0140f00c197
  | 7, 3, 1 => 0x95c8080140f0643f7000090200503c030581970003e0240503c030644370000902005060030649770003e024210140f00c197000090200534403064977000090200503c0304c19700009020053780f00c197000093e8080140f00c61700000024380140f00c196000090140f00c190c8437000080080503c03068197000000200503c0308026600009020050300f000197000090200503c1c000197000000240803c03064326
  | 7, 3, 2 => 0x240503c0304043600009460080140f00c197000000240803c03080326000090200503c190fc327000090200503c03064fc7000090200500c19040977000090200503c2b00c197000093e8080940f00c197000000240503c190fc436000000f8080300f00c196000090200503c0384419700000024080140f00c3d600000024080140f064456000083300503c030642670000939c080140f00c7e7
  | 8, 0, 0 => 0x404090200503c03065c00024080380f00c196024080140f00c19081c090200503c03064267024080140f00c00065c090200503c03064607024c00200503c03065c00024080140f00c616024080140f00c1925dc09020d70140f00c1973e4090200503c03065c093e8080140f00c197024080140f00c19185c09020020140f00c197024080140e03c03065c090200503c03064437
  | 8, 0, 1 => 0x90200503c03041800024080140f0643f60f8090200503c03065c090200503c03064327000090140f00c1910d8091b8080140f00c197024080140f00c1a065c00024080140f000196024080140f00c19041c090200503c1800c19702408014d103c03065c090200503c03064d67024083300503c03065c00024080140f00c206000090200503c030658090200503c030643f7
  | 8, 0, 2 => 0x90200503c2b00c197024080140f00c13065c09020053780f00c197000090200f00c190c98000200503c030642660240833c0503c03065cca024080140f00c197000090200500c1925d809020050300f00c197024080140f07003065c090200503c03064237024080140f00c73065c0939c080140f00c1972c0090200503c03065c090200503ccb00c197
  | 9, 0, 0 => 0x24080140f00c196
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x300c001e0000c0360190003ff07fe0e000c03001e01e31cc879efffc00000000000c037fe0000300c001ef
  | 0, 1 => 0xe03e0f781ff0000007fe00000c0300000003ff00000000300c0000e000c036000cffffff80000ffc0007fff0
  | 0, 2 => 0xfff00c00000000000001e0fff1cc80000000c03601fd1e0000079e0ffc000001e000300c00000000c036019d
  | 0, 3 => 0xfffe0f00000003e007fe0ee03fff00000003e007800effc000078001e31cc80000198da3e659de00000781f0
  | 0, 4 => 0xe03e0f001e00000007ffff000da07fe0ce00c03781fd198000665901fc1f0f81ffffc0007fe00198da380000
  | 0, 5 => 0xc037ff9d198da3ffe00000c037ffffffc000781f0e03e0f00000003ff07fe001e31cc879e0000000001ed
  | 0, 6 => 0x3ff07800e1e31cc801ef1e0e33079e001f03c007ef1e0c03679fdffc00f801f11fffff87e0f1f8da380000
  | 0, 7 => 0xe1ce3378610ffffffffe0e198180e659d198da3e6590ffcc0300000e000007fe001e0180879edffc000079e0
  | 0, 8 => 0x180d83e619dfff3fc9fe62ffcff3ffe101fc1f0fffff003fff8000fffcda3800001980007ff90003ffff861f
  | 0, 9 => 0x198da38618d1e31cc8780e000da30000000000fffe01003ff00000ee03e0f78000e000007fff0000da36659d
  | 0, 10 => 0x1e31cc87800003fffffe0f1fc000fffffffc0007800000300c079efe03e0f781f0e1ce337861f003ff00780e
  | 0, 11 => 0xc037819d003fffffff0198da3e640c003e007800e003c0f601ff000c03781ff000c036659d000c036659d
  | 0, 12 => 0xe03e0f001ef1ffe0f07e0f0000006019d000e337ffffe1ce33079efe1f1c30781ee6725c19a621801808618d
  | 0, 13 => 0x78000fffff07fffe18318c861effff3fc9fe02e7f27c19e62e03e0f07e00ffc00f87ff1000c007fe0c
  | 0, 14 => 0xe03e0f7800ee00000781f01e300c079ef1e3ffc800000031c00780ee1f1ccf861f0030007fe0e180180e619d
  | 0, 15 => 0x1fc1f087e0f198c036659d00000007800ffffff801ff064c5361b9de03e0f00000180d83e019d003ff078000
  | 1, 0 => 0x31c07fe0ee0300c781ffffc3f09fe0019b25c66592198180800000031cc001ef198da380000fff25c99a62
  | 1, 1 => 0x3ffc7fe0efe3fff80000000da3e019dffc18080000198da3e019de1ce337ffff000da36640c198c0300000
  | 1, 2 => 0x1fc1f087e00180d838618de0000000000ffc0000000f003fffffffffff00c7fffffe00007f9f00031cc079ef
  | 1, 3 => 0xe001f0f81f0ffffff801ef198da3e6400e03fff7fe0e198da399a62fffff0000001e300c079e0e00000781fd
  | 1, 4 => 0x31cc801ef1ffe00f800ee0300c781f0e03e00781fee1fffff861f180d83800000001f0fffff1f800067df0
  | 1, 5 => 0xffc000665901f8da3879e0000da36019d003ff0001f1e00c03781f0f843909e38dffc000001f0e03ff07fffe
  | 1, 6 => 0x180180861ed000c030018d1e0180879e0180da3e659de64dac6646cfe0fc3ff810003fff87e0fffffffffff0
  | 1, 7 => 0x1fc1f087ff1000c03781fd1e31cc801e0003ffc7ffef0030000000ee7ce7379e10f980007e5f0fe00007fff0
  | 1, 8 => 0x198da3fff9d1f8da3e7dfde6725c7ffff000d836619d1e31ccf86101fffff8000f180c036619dfff1ccfffff
  | 1, 9 => 0x1e3ffcfffeffffffc800001fcdf3e7f9de03fff7ffff1fbdefe7dfffffffff81ff000da07fe00fff3fc80000
  | 1, 10 => 0x19bff3fff9f000da06640ce0300c001ef003fff8000ffffffff81f01e71dc87beff9bfaffe5ff1fc1f087e00
  | 1, 11 => 0xffffff879e0fe3fcfff9ffffc1f0ffff01fc00007e00003fff7fe0f1ff1fc87fefe03e0f781ffffcda3ffff0
  | 1, 12 => 0xfffe0f7ffffffc000ffff0e0320c180621e31c0879efffc003801f1ffc0007ffe01fc1f080000e6725c00000
  | 1, 13 => 0xe03e03781fff83f8ffe1ff198da3e7dff003ff07ffff0000007fe0effc00f801f1198df3e659de03e0f781ef
  | 1, 14 => 0xfe31ccff9ffe6725c000621e0000079ed1fb1ec87defe1ce3378610e03ffff81ffffffff8000f198da3e7f9d
  | 1, 15 => 0x1fcdf3e659d00325c7ffff003ff07fe0f00325c00002fff1ccffff0ffcda3ffffdffffffe659d1e01c087800
  | 2, 0 => 0xe1ce3378600198da3fe5ffe1ce0378610e6704c19a621981a086400198da3fffffffffff879efe00e3378610
  | 2, 1 => 0x1831cc879ef198da38018d003ff0ffe0e198da3ffffde03e0f781fee1ce33780101fc000800001e31cc879ed
  | 2, 2 => 0xe6725c19a021980006659dfe3fcff81ff198df3e7f9de0000f001f1e03e0f7819fe1fe3f787ff1fcdf3fffff
  | 2, 3 => 0x6659dfffe0f7fff01ff1fc879efe03e0f7fffff98da3fe5fd003e0f0000fe03e0f7fffffff1cc879ef
  | 2, 4 => 0x1ffff0ffe0e0001f007e00003ff37ff9f19cdb3e679d003ffcffe0fffc0007e5f01e3ffcffe0ee18e2378410
  | 2, 5 => 0x1ff1cc879efffffff00000e03e0f781fffffffff800ee00e03780101f8da380000e6400c00060e03fff781ff
  | 2, 6 => 0x3e0f781ffe03e0f6019d1fcdf380000ffc0007ffff1fcff387e000000007fe0e003fff80000ffcda3e659d
  | 2, 7 => 0xffffff8780e1fcda3e7f9d1e31cc879ef018c236059d1fc1f0ffe10e1ce337fe10e03e0f787ff1fcdf387e00
  | 2, 8 => 0xe03e5f781ff01c03000600ffcc037fffd1f8de3e7d9dfe3fcf80000e03fcf7f9ff1e31cc879ff1e3dcfe79ff
  | 2, 9 => 0xe03e3f781ff18318c801efffffffe019d003fffffe0e000000001f100000f80001fffe0f781ff00300c079ef
  | 2, 10 => 0xe1cff3f8610ffc0007ff90ffc00f801f0f9bfff80000e03e0c781fffe3ffffffff1fc1a087e00003fff801ff
  | 2, 11 => 0xfffff380000e0320c781ff003ff3ffe0fe03e0f601ff0031cc0780e003ff00000e00000007e001f8da3e659d
  | 2, 12 => 0xe6725c01862ffc0007fff019bdafe65ff198da3e659f18300c061ef003ff37fe0effffff80000e0320c00000
  | 2, 13 => 0x1fcda3e659d1e3fff879ef0031cc8000f198da3fff9fffffff80000003fff0000f00300c601ffe6725c18062
  | 2, 14 => 0x1f080000198da3864001fc1f087800198da38000d003e037819fffce337fff0e1c00078610ffce33f8610
  | 2, 15 => 0xe6720c19a621fc1c087e000000007ffffffffff800000000000018dffc0007fff11ff1cc87fefe1cc2378610
  | 3, 0 => 0xffc0007fff0e0725c18202ffffff80002ffffcf800001e31cc879ef0000000000f198da3e0410000e307fe00
  | 3, 1 => 0x7fffde03c0f781ff1e31cc879effffff07fe0e198da3e65fd000000781ff198da3e65fde6725c7fe62
  | 3, 2 => 0x7fff0e1fe7f78612e1fff37fe1e000e3078600ffc180ffffd003ff07fe1e1e31ccfffff000000079ef
  | 3, 3 => 0xffc0007fff01e31cc87fef198fb3fe79dfe3e0f7f9ff198da3fe79d1e31cc861ef00000019a62003fff8000e
  | 3, 4 => 0x1e31fc879efffc00c801f1ffc0007f9f0ffc00f001f1ffffffffe001e31fc87fef1e31cc079efe6324c19862
  | 3, 5 => 0xf9cfb3fe79d018c23604101ff3fc87e02003fff8000ff980007fff00001f07fe0000318c061ef1f80007fff0
  | 3, 6 => 0x1e300c001ef1e33dc879efe03e0f0000efe3fcf879efffc00067df00000007ffff1e318c879efe03e0f781fd
  | 3, 7 => 0xffc00f801e1e0325c19a62003ff07fe0ee03faf7e5ff1fc1f087e00e1c00300010e1ce33787f11e31cc8798f
  | 3, 8 => 0xda38000de07e1f783ff1f8da3ffffdffffaf800001e31cc8000e000e3300000e03e3f787fffffdef80000
  | 3, 9 => 0x7ffff1fbfff80000198fb3e659d003ffc7fe0e1e31cc879eee03e0f781ff003c0f001ef19bfffe659f
  | 3, 10 => 0xe6725c19a60003e0c781ef06405001a00ffffff87e0000000078610e0421018200fffffff8610e1ce3300000
  | 3, 11 => 0xffbfefffdff1e000c801e1f9bfafe659dfffffffe5ff1e31c0079eefffe007fffe19bfa3fe59f1f81e087c00
  | 3, 12 => 0x19bde3e7d9f183ff0fff8f1e3ffc879ef1e3ff07ffeeffc00f80000ffffaffffff1831c08798f06304c01862
  | 3, 13 => 0xfffff3fffff19bff3800001fbffffffff1fbdefe659dffffffe6590ffffffffffeffcda07fffc19bff3e659d
  | 3, 14 => 0x19bff3ffe0e1fbdef80000ffffffffffd1e3dece7defffffffe7dffffffff8618df9bffffffffe6400019a60
  | 3, 15 => 0xfffff07fff01e3fccff9ef1fbdef879eff9bfaff81ffffffffffffffff1c07fffe00325019a02fffffffffff
  | 4, 0 => 0xfffdefffffffffffffffff1e31ccfffef1e000000000ffffff7ffffffffffff9fffffffffff9fffffffe640c
  | 4, 1 => 0xfffffcfffff1e00007ffe019bff07ff9e1fb1cce7dfff9bfaf80000f9be0f7e5fffffffffffefffffcffffff
  | 4, 2 => 0x1e31cc8618d19800380191
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4a348daa9ef289c87e219d957ff07feae6abc8fea9ff5e35cdaf9efffeb7a55750bdfff7fffbf4a348daa9ef
  | 0, 1 => 0xeabe8ffa9ff956b707fea6289c87c0119957ff0556084a348daa9ef289c87e219dffffffd5759ffeb7a7fff6
  | 0, 2 => 0xffffffd57594a20082a9e6ffffffd57596abc8fea9ff5e21482f9e6ffeb7a7fff64a348d80149289c87e219d
  | 0, 3 => 0xffffffd5759957ff07feaeffffffd5759803e807a8aeffeb7a7fff65e35cd85149399da7e659deaaa0a7a9f6
  | 0, 4 => 0xeabe8ffa9ff0000002a8a6957ff07feaeeabe8ffa9ff398922665941541702fea6ffeb7a7fff6399da7c4519
  | 0, 5 => 0xbdfff7fffbfbdfff7fffbf289c87ea9bfffeb7a7fff6eabe8fd0159957ff07feae5e35cdaf9ef4a348daa9ef
  | 0, 6 => 0x957ff07feae5e35cdaf9ef5e21482f9e64b74bdaafef7ebdcfef9ff6a800f801511555f585609ffffffd5759
  | 0, 7 => 0xa1ca3250610fffffffffff399da7e659d399da7e659dffffffd5759ffeb7a7fff65e35cdaf9efffeb7a7fff6
  | 0, 8 => 0x389d87e619dd763781de62b5cb72556101541702fea600148580009ffffffd5759bdeb727ffb600148580009
  | 0, 9 => 0x399da7e659d5e35cdaf9ef399da7c4519956b75ffea7957ff07feaeeabe8ffa9ffffeb7a7fff6399da7e659d
  | 0, 10 => 0x5e35cdaf9ef957ff5ffeaf0000002a8a6ffeb7a7fff65e35cdaf9efeabe8ffa9ffa1ca3250610957ff07feae
  | 0, 11 => 0xa8be87fa9bf001485aa8af399da7e659d957ff07feae6abc8fea9ff289c87ea9bf289c87e219d399da7e659d
  | 0, 12 => 0xeabe8ffa9ff1555f585609289c87e219d0000002a8a6a1ca327aeb634b5c22f8bec6625819a62181585a618d
  | 0, 13 => 0x956b707fea6fffffa7fffe5a358dae9ef95437015600c7627819e62eabe8fd01596a800f80151957ff07feae
  | 0, 14 => 0xeabe8ffa9ffffeb7a7fff65e35cdaf9efdf7ffdd57491435c02f8aea1deb7d0619957ff07feae389d87e619d
  | 0, 15 => 0x15417005600399da7e659d956b707fea66a948f801592cdcd7e339dffffffd5759389d87e619d957ff07feae
  | 1, 0 => 0x957ff07feaeeabe8ffa9ff9543701560039892266594399da7c45195e35cdaf9efbdfff7d5719c6625819a62
  | 1, 1 => 0xdf7ffdfffefffffffd5759289c87e219dffffffd5759399da7e659da1ca327aeb6399da7e659d399da7c4519
  | 1, 2 => 0x15417005600389d87e619deaaa0a50150ffeb7a55750001485aa8afffffffffffffeab4a7f9f65e35cdaf9ef
  | 1, 3 => 0xeaaa0a7a9f6fffffffffff399da7e659dfffffffffff399da7ccd3bfffffa557585e35cdaf9efeabe8ffa9ff
  | 1, 4 => 0x4a348daa9ef803e807a8aeeabe8ffa9ffeabe8a7a9fea1deb7d0619389d87c41190000002a8a67fa96a6fdf6
  | 1, 5 => 0xffeb7a777d47fbdefefdff399da7e659d957ff055608eabe8ffa9ff985795b638d6a800a00150fffffa7fffe
  | 1, 6 => 0x5a358dae9ef289c87e219d5e35cdaf9ef399da7e659d531da8664ccb48b425501000148580009fffffffffff
  | 1, 7 => 0x15417005600eabe8ffa9ff5e35cdaf9efdf7ffdfffef0034802a8aea5ca7251610fbab2a7edf6ffeb7a7fff6
  | 1, 8 => 0xbdfff7fffbf7fbdefefdffc662583bae6389d87e619d5e35cd8514900148580009389d87e619dfffffffffff
  | 1, 9 => 0xdf7ffdfffefffffffd57593dddf7e779dfffffffffff7fbdefefdfffffffffffff957ff07feaed7637815640
  | 1, 10 => 0xbdfff7fffbf111da06648ceabe8ffa9ff00148580009fffffffffff5e75ddafbeffbbfaffedff15417005600
  | 1, 11 => 0xffffffffffffebfcfff9ffffeb7a7fff615417005600957ff5ffeaf5f75fdaffefeabe8ffa9fffffffffffff
  | 1, 12 => 0xfffffffffffffeb7a7fff6c22208188625e35cdaf9ef6a800f80151ffeb7a7fff615417005600c6625811240
  | 1, 13 => 0xeabe8ffa9fffabf8ffe9ff399da7eedbf957ff07feae0000002a8a66a800f80151399da7e659deabe8ffa9ff
  | 1, 14 => 0xfebfcfff9ff420008000405e35cdaf9ef5f35edafdefa1ca3250610eabe8ffa9ffffffffd5759399da7e659d
  | 1, 15 => 0x3dddf7e779d0000002a8a6957ff07feae00000000000fffffffffffffffffffffffffffff77dd14014005000
  | 2, 0 => 0xa1ca3250610399da7eedbfa1ca3250610c6625819a6211012004400399da7eedbffffffffffffa1ca3250610
  | 2, 1 => 0x5e35cdaf9ef399da7e659d957ff07feae399da7eedbfeabe8ffa9ffa1ca3250610000000000005e35cdaf9ef
  | 2, 2 => 0xc6625819a62399da7e659dfebfcfff9ff3dddf7e779d6a800f80151eabe8ffa9ffebfebffafff3dddf7effbf
  | 2, 3 => 0x22084fffffffffff5f75fdaffefffffffffffffbbfaffedff00148580009eabe8ffa9fffffffffffff
  | 2, 4 => 0x957ff07feae15417005600bdfff7fffbf39ddb7e679d957ff5ffeafffeb7a7fff6df7ffdfffefa18a2250410
  | 2, 5 => 0x5e35cdaf9efffffffd5759eabe8ffa9fffffffffffffa08a02500107fbdefc555942000800040fffffffffff
  | 2, 6 => 0xeabe8ffa9ffeabe8ff21dd3dddf7c5719ffeb7a7fff615417005600956b707fea600148580009fffffff77dd
  | 2, 7 => 0xfffffffffff3dddf7e779d5e35cdaf9ef299ca7e259d15417005600a1ca3250610eabe8ffa9ff3dddf7c5719
  | 2, 8 => 0xeabe8ffa9ff01403000600fffffffffff3d9de7e759dfebfcfd5159febfcfff9ff5e35cdaf9ef7ebdcfef9ff
  | 2, 9 => 0xeabe8ffa9ff5a358dae9effffffff77dd957ff5ffeaf0000000000000000580001fffffffffff4a348daa9ef
  | 2, 10 => 0xa1ca3250610ffeb7a7fff66a800f80151ffffffd5759eabe8ffa9fffffffffffff1541700560000148580009
  | 2, 11 => 0xffffffd5759c222083a8e6957ff5ffeafeabe8ffa9ff5e35cdaf9ef00148000008000000000007fbdefe75dd
  | 2, 12 => 0xc6625819a62ffeb7a7fff67bbdafeedff399da7e659d5a358dae9ef957ff07feaeffffffd5759c2220810040
  | 2, 13 => 0x399da7e659d5e35cdaf9ef00148580009399da7eedbfffffffd5759001485800096abc8fea9ffc6625819a62
  | 2, 14 => 0x399da7c451915417005600399da7c4519a8be87fa9bfffeb7a7fff6a1ca3250610a1ca3250610
  | 2, 15 => 0xc6625819a62154170056000000002a8a6ffffffd5759081485a218dffeb7a7fff65f75fdaffefa1ca3250610
  | 3, 0 => 0xffeb7a7fff680421010200ffffffd5759ffffffd57595e35cdaf9ef00000000000399da7c4519956b707fea6
  | 3, 1 => 0x2a8a6eabe8ffa9ff5e35cdaf9effffffa7fffe7bbdafeedff0000002a8a6399da7e659dd76b787fee6
  | 3, 2 => 0x2a8a6a1ca3250610b5fff27febe814a3050600fffffffffff957ff07feae5e35cdaf9ef0000002a8a6
  | 3, 3 => 0xffeb7a7fff65e35cdaf9efb9dfb7f679dfebfcfff9ff399da7e659d5e35cdaf9ef0000000882200148580009
  | 3, 4 => 0x5e35cdaf9ef6a800f80151ffeb7a7fff66a800f80151fffffffffff5f75fdaffef5e35cdaf9efc6224819862
  | 3, 5 => 0xb9dfb7f679d218822404101541700560000148580009ffeb7a7fff6956b707fea65a358dae9efffeb7a7fff6
  | 3, 6 => 0x5e35cdaf9ef5e35cdaf9efeabe8ffa9fffebfcfff9ffffeb7a7fff60000002a8a65e35cdaf9efeabe8ffa9ff
  | 3, 7 => 0x6a800f80151c6625819a62957ff07feaefbbfaffedff1541700560020800200010a1ca32506105e35cdaf9ef
  | 3, 8 => 0x148580009eafe9ffabfffffffffffffffffffd57595e35cdaf9ef00000000000ebfebffafffffffffd5759
  | 3, 9 => 0x2a8a6ffffffd5759399da7e659d957ff07feae5e35cdaf9efeabe8ffa9ff6abc8fea9ff399da7e659d
  | 3, 10 => 0xc6625819a62ca3e8dfa9ef04405001200ffffffd57590000000000080421010200ffffffd5759a1ca3250610
  | 3, 11 => 0xffbfefffdff4a000d80141fbbfaff65ddfffffffffff5e35c82f9eefffffa7fffeb9bfa7fedbf15016005400
  | 3, 12 => 0x3dbde7efdbf9d7ff5fffafdf7ffdfffefdf7ff87ffee6a800f80151fffffffffff1c35c5af9af46204809862
  | 3, 13 => 0xfffffffffffbdfff7d5719fffffffffff7fbdefe75ddfffffff77ddffffffffffffffffa7fffebdfff7f779d
  | 3, 14 => 0xbdfff7fffbf7fbdefc5559fffffffffff5f3dedefdefffffffffffffffffff77ddfffffffffffc6625819a62
  | 3, 15 => 0xfffffa7fffede3fcdff9ef7fbdefefdfffbbfaffedffffffffffffffffffa7fffe84625019a22fffffffffff
  | 4, 0 => 0xffffffffffffffffffffffdf7ffdfffef5e214805140ffffffffffffffffffffffffffffffffffffffff77dd
  | 4, 1 => 0xfffffffffffdf6b787ffe6bdfff27ffbe7fbdefefdfffbbfafd4559fbbfaffedffffffffffffffffffffffff
  | 4, 2 => 0x5e35cda71cd28800780111
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 530 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 530 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 530 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 530 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
  | 5 => 29
  | 6 => 216
  | 7 => 136
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe8be9100e83fa9bbe6c2841cd961f15ed8b5fcc4d214e2d1d07e7903c14e2b13bebdf706b1744881881d8a718789407a83fd177e7cac07e36db0b32663fc8bb55e57be7a541f25c852044c1b486f832e46663e15407261222c79a9c22be8dd4629eadfe32990773021abaae020761ba11504d434
  | 6, 0 => 0x41f6b000419260b7417c5d423f8979b43ebf5c103ea34f7a3e51fe3b3d7b1e3a3d2718ad3c3366fc3aa1aa6a3a7f4ed938d4e1af37ee6b1130b17a1b302b94062f364e4c2eb1aa0b2ea6c05d2e80e4e22e6f67852e346ced2ddb3bc92aef28452ae33e892ad006ef283a5cab2531939823a42b1a228dce7421e87aa9218bc20820c3fe2c2014b8841fe205301f118f3c1d7550671d3ed48e1ca505a11c4478291bdc203c1bbefd001b8989a619b9c86818c510ff16b85f721411bdaa13e23a6c13b13c8e106d9edf0eccb7400d8687440ae213d90a9cf5a1099008e706aa9b830524aa2c05205a4f04ee497a031b0e22014d1963013b890c0105986200339b29
  | 6, 1 => 0x90fb28698fa573e08f68493d8c851cd58bc0dc3188b703e68478c23d82f3bceb809fd8707f5b88137eed42a27e8081947d9e80da7cacf5f97bb3936c7acc2fde7a2269da78684e6277bb559077164b9f764d3db57574ca91736c3eab7319db9a717818f870259ab46fe5d5ef6fcecbca6d89a1566c5e9d666b3a220b69904ec964f3716564b60e4e644c16fc63e8e7d062b810eb625da838611c9e3a61113cc260804f1e606504665fc3552a5ef768e45ec6a52c5dd275755c6222725b69e4945b4dc5895a2cc3f4541ccb8352b7de0e527ccdf04f99b7914eb4e2dd4afcadc34940b5f648bfad1f47a969a647989971476ee9434769244143a5743a43a4ce57
  | 6, 2 => 0xe4e004dee3e26edde2cae4a0e2a22ed1e03c95e6dfd42396def7e78cdca51aa6db2c04c2dafe2dacd9faecedd98bc8e9d8cca263d6985041d6443990d4cc5423d15b7c90d000bef7cb5b9707cad5cd5cc9326c37c83f717cc6fa342cc6a5e9eec59bd0c0c5627f99c4d78a53c3b8384fc2c2898fc135870abff74d00bebd2cbbbe396f36bb50a754ba839583ba39020eba0e68efb91fed18b8b8baf5b80fdac9b699ffd9b6187b80b53b688ab40a363cb35d6a39b2454cc9b1c9a275b194ccd3b0b62913ad81abe0aa9b79a9aa939139aa4ba25ea59a5c9e9ea023f69dccd3d09d1ecbc39c478ced9b3c76da9a6cd13e99c5211d958dbf9b951b02e393c45b12
  | 6, 3 => 0xfd76da79fd5cace3fcf71076fc697111fad3ffe0fa1b5c1bf8421c57f78b280ef771d5aff69a08d6f61649e1f4e87bcaf12bd3c4edd2f3c1ed440628ed1e51c1ebb2e6e3ea72c138e95e0499e7d82b47e6527f1ce563d517e51c3929e51551c6
  | 7, 0 => 0x941af69191869cbe8c8c40a7845870678302b3d680b185227f2d59fd7ac3e10879ff8fe975d4877f6cb455396c96dad26bf88c4168f8c50e68c0f37f67e36ec2679b211f664a2e4d6608c41362df652162125aeb5eec2d245ab5abb157c4634856713ef9538ed0be5310cae85164663951529dc44f85907a4e31041e4e14e5134def43ed4d2f3c8a47e56217448b5842417604ab3c5cd0913be83f2a34d1c21a33513a603092a0e228f2496d267c8539261b7d8624c4815c23bebf2122f2b390212bd5321c91f0b5196926bf194d07b4189246be17c5189417a485a013ec0a3313cb5eb40f88aeee0c11c00d09c8d28f0544cdf60402104d0346c6ec02f5fddb
  | 7, 1 => 0xf29bf981f205a4efefb5a3deeeca28f2ec58a0dbec01c0ebebf3dd49e9e3dfc4e5f93c5de4d4507ee2a072a0e010dfbade7c5035dccedae9dc5b1b28dc06615adb7c6105db4ac3adda067d68d982c8fbd916e5cfd80e38fad7fdd228d2925225d14e23decdc54d36ca94fea2ca146f43c8357a45c708d5a6c68acfd0c4cca2acc43bc065c41fa15ac169a7a0c0a94172c08ae272bd66d24bbb5f66ffb9daa94fb96d0978b95ca379b8b93da7b37b151bb158ad0fb14a7c74b0bd8805afe37ca7af0a244eaa7319c3aa6baa8baa454a00a42a80b8a3dc3944a07a6a93a022680c9de491ff9dc0a26d9b0e758499d4553f98fd6fd796ae0ced966e67f09437159c
  | 7, 2 => 0xff731af6ff33d146fee73185febb539efcd4c3e5fa02b812f75ba0adf303c3f4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x48020308100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x141455014545544
  | 6, 0 => 0xeffee69febaabdea
  | 6, 1 => 0x7fea8f8d6aebeeb6
  | 6, 2 => 0x6baabbed7aeebaab
  | 6, 3 => 0xe63a7baaf9aa7bbe
  | 6, 4 => 0xafaaaebbfbaafb7a
  | 6, 5 => 0xefa6debeaaadfeda
  | 6, 6 => 0xeaaaeeaebebf
  | 7, 0 => 0xfeaaebbeeaaebabe
  | 7, 1 => 0xbbaafbeeafbabeea
  | 7, 2 => 0xabbfbffeeaebeabe
  | 7, 3 => 0xbbbeabffebaeeebf
  | 7, 4 => 0xbeeb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
private theorem z5_416 : ∀ i, 416 ≤ i → i < 428 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 416 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 428 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)))))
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
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1439 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 1424 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1439 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split z6_576 (range_split z6_592 z6_608))) (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704)))))) (range_split (range_split (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784))) (range_split (range_split z6_800 (range_split z6_816 z6_832)) (range_split z6_848 (range_split z6_864 z6_880)))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960))) (range_split (range_split z6_976 (range_split z6_992 z6_1008)) (range_split z6_1024 (range_split z6_1040 z6_1056))))) (range_split (range_split (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136))) (range_split (range_split z6_1152 (range_split z6_1168 z6_1184)) (range_split z6_1200 (range_split z6_1216 z6_1232)))) (range_split (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328))) (range_split (range_split z6_1344 (range_split z6_1360 z6_1376)) (range_split z6_1392 (range_split z6_1408 z6_1424)))))))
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
private theorem z7_800 : ∀ i, 800 ≤ i → i < 815 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 800 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 815 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)))) (range_split (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 47 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (18437878164920205312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_109524__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_109524__k11_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340281961332168419027322915222884188160 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340118819770520540123029225732592107520 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18437878164920205312 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 9) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_109524__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_109524__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 7 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 9
    ⟨fun i => (54 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (30 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_109524__k11_aux
theorem PEqualNP.Outside.V_meta_109524__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281961332168419027322915222884188160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281961332168419027322915222884188160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_109524__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_109524__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
