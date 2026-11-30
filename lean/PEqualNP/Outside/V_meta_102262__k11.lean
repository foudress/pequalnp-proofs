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

namespace PEqualNP.Outside.V_meta_102262__k11_aux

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

end PEqualNP.Outside.V_meta_102262__k11_aux

namespace PEqualNP.Outside.V_meta_102262__k11_aux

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

end PEqualNP.Outside.V_meta_102262__k11_aux

namespace PEqualNP.Outside.V_meta_102262__k11_aux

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

end PEqualNP.Outside.V_meta_102262__k11_aux

namespace PEqualNP.Outside.V_meta_102262__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_102262__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_102262__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_102262__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_102262__k11_aux.BaseMask_aux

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

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff00f000a0000000ff00f000a0000000ff00f000a0000000ff00f000a0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffccf080a0000000ffccf080a0000000ffccf080a0000000ffccf080a0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_61
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (21, 29), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (36, 44), (37, 45), (40, 44), (40, 56), (41, 45), (41, 57), (48, 56), (49, 57), (52, 60), (53, 61)]
def r1sG : List Nat := [12, 13, 13, 21, 24, 25, 25, 28, 28, 36, 37, 40, 40, 41, 41, 48, 49, 52, 53]
def r2sG : List Nat := [44, 29, 45, 29, 56, 29, 57, 29, 60, 44, 45, 44, 56, 45, 57, 56, 57, 60, 61]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [45136232658988, 45187570936888]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f03f01e7df03c7d646e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff55fa3f5fffff17d7d64ee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 39), (12, 44), (13, 29), (13, 45), (14, 46), (15, 31), (15, 47), (18, 50), (19, 51), (21, 29), (22, 54), (23, 31), (23, 55), (24, 56), (25, 29), (25, 57), (26, 58), (27, 31), (27, 59), (28, 29), (28, 60), (30, 31), (30, 62), (34, 50), (35, 39), (35, 51), (36, 44), (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (48, 50), (48, 56), (49, 51), (49, 57), (52, 54), (52, 60), (53, 55), (53, 61)]
def r1sG : List Nat := [7, 12, 13, 13, 14, 15, 15, 18, 19, 21, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 30, 30, 34, 35, 35, 36, 37, 37, 38, 38, 38, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 52, 52, 53, 53]
def r2sG : List Nat := [39, 44, 29, 45, 46, 31, 47, 50, 51, 29, 54, 31, 55, 56, 29, 57, 58, 31, 59, 29, 60, 31, 62, 50, 39, 51, 44, 39, 45, 39, 46, 54, 44, 56, 45, 57, 46, 58, 47, 59, 50, 56, 51, 57, 54, 60, 55, 61]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [47395217681464, 33084773182493, 41846371594791, 27715811881528, 46308794113324, 27544349258269, 58459440688184, 58338929220908, 41880731331623, 33050413445661, 47378037942066, 41910679313708, 25353832770589, 45136232658988, 41880479673398, 47378239140391, 58502003762988, 58390333959224, 57295251646252, 41846371593255, 45187570936888, 33101953051677, 58403605392413, 47464576464940]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 32
  | 5 => 393
  | 6 => 1414
  | 7 => 836
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf8839bfbf6a4b9d8f43c8812ec2c04a3dc1a814bda163d65bdda447dbb319c7fafc0aa1baa5610b1a4d173d9a057a7fca01f7f209b3121619052f11b8a45707987edbddb7757b0f56e2423dc651b630c64ab48084e1ff6bf4b852fe346f0ee783f635f5b364caa1a30ace35f1eb7fa011d2752e5192c37dd15cf2dd50e8c7c7a
  | 5, 0 => 0x2e93cbe22db571d92ca89ac32c10e95f2bc0f0772b4a0d592aeb8e6d2abccf0528623add28298c5f26f362a12678c45624d3bdbe2498ab2c23fb916f2393bfa62382a39422850d93227aa82221bc6fb52167f8412144cd87202215df1eacbaca1e6e03ac1b879f731b0658351a077bf219af1b5316226c97161a2ae2157eec50144412d412dd2555129ad85212376c3d11147760108072150f39d7cb0e7a38bd0d4762a50d213aee0ce2912d0ca3b5de0bc40be30a627c8c09fe35bd09e23af3097a980908b3fa71089e75c2086f6d4f0830d45e07401a4506f786ca06a3dd37067907ca05e83272056a2c9c0546aba4030659ca02e354b502c31dfc00b767c7
  | 5, 1 => 0x531087ab52933622527cfa7251579800515210cf4fadc8374f91351b4cc98f984c51e1ab4c44a3f04c0844934bdd3b164ba9d3944b8bb8494b44d30649eb0b5849cc55c04984b28f4914686048fd3c85472e3aed462a92bd45887d33457a8313449ee7c743c748e242a0af6b427ea5714010baac3f83dc9e3ef04f653ee167a23e6d59643e50baa03d26bf1a3cfab48c3cf59fa73bd339743b99af2c3b7055253ad5189e3aa7a727383a5c1737b5682537b526f4377c4b0137789c9b370409c436899e94357788fa34b8e897347fdc55347411ee3441ee6132dec13332bda591329abcad328ccaff326a5fd6325ea5a93253a92931bab7cc30ace35f2f818526
  | 5, 2 => 0x7692810d762c52bc762410f97543426b746ab2f274324a97734f6e0173235df5722a647a71df150e714d45e77123aeb770efef186fda28d76f61fc736f5418d16e78d7ef6dfda1fb6d74c6496d5448c16d2bcc416d2391ec6c70920d6c0df9536b8dc2586a0153b269113ef8681dc747675e1eb86607e9a265ac33fa6556bf366500278664c357dc6497f15364388f0f642b906a637fe9cf626cc3a46246c9d0620fd13e61728082615cd9b460e67f26602f16715fe54da95fb2627c5f9dcd7b5f5124165ee1c97e5edc9c8d5e6923735e21adf85e02bb075cfb0bd05c70e6e25ae716df59df37c55987f2eb58a4999a565b9f975622c6bb53a08b6b5357b00e
  | 5, 3 => 0xa33029baa2ff1743a2f07a30a12be5d4a0f74213a029d64e9f63206d9ef723e99e8c9e819c64a5399c4fb3119b9f20a69b4c3c059a4b590199bd0b2a997aa9a79914d1369904beb7988011799856a4da9802659697cce975975225f297318d6295a52cd595594c6a948480a3922d3fdc9095d8ee8f4f3ea48f4176b68d6fb8cd89737583896db04688f5a3d988f088b388c30804882ec06287624bd587328278853937df84eb354f844886e68310908082aea741824744ee8034ff6d7f8cc4487f2efde47db3ffd17d4f84c87d3b0b677cf49cf17cadb8737c1dbcf07ba1fb137b63b62d7a1d1be3793eb5f378e4261f78a303647877809e77bd007077213a64
  | 5, 4 => 0xc9a64365c98cbca7c915c72ec7cf6b27c793cf94c68c205dc68a8c93c40612dec39f6a87c30b3a03c2f2f18fc2d74638c258d03dc1919657c0262185becd1b04be4ac341bcaaadbebc7ca53dbb73f305ba6821ddba5f5006ba449327ba346190b995cff5b91b8a2db87bd069b71d26eeb5da81c9b5d21a6eb5a82bdcb4efdc6bb495432eb449daadb434601db403fbaab341ad12b2febf6eb2fde186b26b3235b1d0d4cab1c37edfb109a34ab04ebfa5b019babeaf862d85af65eff4af4200cbae93e950adc701dfad9879ccad6be8bdad35284dad21a04eab23472daafb3adaaaf3fec4a832ed7fa7fed1d9a6ee81f2a5dfe605a5af0442a4796e17a35383b1
  | 5, 5 => 0xf98a2e4df958e624f8556f18f7c28bcef558a944f52fddf7f4021333f32fb31ef3221e1ff21a69cdf1bc4a44ef58c7c9eeddbb15ee79d72beda7d34aed9720cbed53881eed0ff610ecf60d84ec385d94ebef468debb7e2cdeba4d05beb3f04beeb3ba463ea3852cfe85e37a7e7e8fe4ce79ed4c7e6fc462fe65384dfe58ce89be4e29a5fe4adf103e43cfb54e34d3b3ae2a7b7abe22d262ae18c318ae0bc32afe0268683df6acc31df128eeede137640dde63c65dc33b178dc0bae4cdb8ece4adaeb878ed8f31100d8cae203d8c44284d8c30ee3d6a33cbad64da602d5a224e9d4ce6d2fd461583bd418ed4ad15e6693cba49ca0ca1f7d04c9fb71b4c9d5a47f
  | 5, 6 => 0xff7162eafe99ebb6fd5fcb71fc3dead4fbcdcfd0fbc8a7a1faac8760fa210620f9a8af1c
  | 6, 0 => 0x9edd5850996049b097f4255096402b7094cec42093c1f170923a497090ca4c609019cd608f4d4d408eb11d108a115d8088b9c370846175407fe25ca07f819730784074c071ebcc6070b6e2706e534f106de02a206d9735906b6b95906a21a96068b2e440684843b067c58150676a099063e36ac061ec7a905eabb9705ab745c05810d2f0573298d0567fa51052d6e860524aa2c04e437fd0476d0890434951c03fe10b503ce392c03ac249f039208d6035dc2d9031baaee02de5f1b02d338cd02cdd66e02b04a20023fab940207ae4701e875c101925d2d018fecda01766d81013b890c0115eb390105986200f97fa300ea61a6005cc4350045c7620010041b
  | 6, 1 => 0x1768ed6f175787351746a36f173fcca6172573a8165cf8641654102916432b461555492d154ed0c314d687991487069a146dd678141724b913b13c8e13678a1a134044b812e6d71512dd255512b7be2112863df51238304e122e34fb11b98cfd1182c6e9116a6439113fa3ab11154bd010f5bbce10ef39b010ee9665108dfb00105b092c1044947410425b500ff03ee00fc58b2c0fb57c4d0f7738da0f47b66e0f39231c0f323d150ef7b7110e49ffdb0dee402b0db0d3410da2053a0d4698c10d403b2c0ce919930ca4f57c0c90f5580c76b2fc0c5be1980bc473aa0b8dbacc0b8161930b1419d90ae66c630ae213d90a98adaa0a82b9610a5a9dcf0a0ed4f6
  | 6, 2 => 0x223f170821f40ce021d6d25821a14174218bc208217ea90520eaf1c520a75a512090380e20182ba12014b8842013107b1fe205301f6445561f601c511f511eb71f4a28031f43fd461f3a37181eef54901eae35bc1e84d39d1e7df9bb1e6e03ac1e586d1a1e3c4e0f1dfc4fb01de8a87b1dca00fa1d815c911d69ae611d030f481cb356241ca61ea31c7cb5f41c70d18a1c4478291bdc203c1bd1cc271bcba7ce1bbefd001b6b0eae1b59c8011b086a1c1ae554351a81704b19f58fc019b9c86819af0e961957576218e348b818c510ff18917f9418778ab4185ae160184b91ca1807907d1802eef717d0e5d917b900e117b154481783d36c1780280517744cf8
  | 6, 3 => 0x2bac739c2ba094b72b82e5772b7594362b6cc0692b3667192b360b8e2aff67d92aef28452aed83162ae868082ae33e892abba3112ab796802aa184d62a1cd3222a13024d29f7ba8529c07ba3296764912956deea294ed9c1294cfc6729450b2728e9a92228b9c5e42872822328563424285367de27e1f9eb27bf8f0327bf349027bc39d027b860b627ab8edf2791efa12749ceb726ebfa1426aab89b2678c4562675e9362671c66c2620b92626135ace2608ac4425eb7b9e25999f732591c76d256186ad24f266bc249561be2492409523ca24ee23c6143323b5113223a42b1a2393bfa623868f5123429f96232062ec22fbe34522e4e374229c36a3228dce74
  | 6, 4 => 0x36419409361d32bd3619abb135e23bea35bd9f7035ae06d035ab712835a3a0cb358231293540167d35389f9734eea3f034bd92e334b8e8973459aef934173658340c055d33c91f5733bf6f823385f8263376f899337044fd333c7658331278fa32dcb7c432d0cb1032c1a86e32a284ca323269883231cd20322057b631cf1e5b31be3162318cca7d310afcac30bf5dbd30b17a1b30a33eb2309d316f308b8d4b305bb512303758fe2f8185262f5cbd842f5852db2f5733242eef713d2ee471112eb1aa0b2e8223a12e80e4e22e3e0f752e346ced2ddb3bc92d7eac952cfd4cb22cf5eb502cce2c512c625e172c25485b2c076e612c03c04f2bc998c72baf016a
  | 6, 5 => 0x417c5d42417ae7e741135bbe410447d340df7ef740d19f5740af9070407c203440318a9a3fbe6cdd3fa021c53f6a061b3f5575473f313b653f11611b3eded28a3ebf5c103ea34f7a3e51fe3b3e12c7723da2639c3d7b1e3a3d39b9683d3209773d2718ad3cc5e1b93cc117773ca896f23c6ac8df3c5d338d3c5919dd3c2d8a3e3bec57983bda3af93bd5ac933bcc4b8e3bc9a6543b8623143b7a7d2d3ae6eff43ad7d8023a8d85f33a48ea8e39d4ef2839d2a2ef39cae746395f96ae393f15b638cc097538a997b9382e8b053827a0bb381475cb37f7e62737d0704f37698972371fff31371992e836f0090f36e7f0bb36e6415536db4df636948cac3685a835
  | 6, 6 => 0x4c4635e04c1264334bfbcd8a4be9badf4bd047704bb7caf64b3060ba4af995ea4ab096b74aaf9a9a4a5305234a4de9fd49eb0b5849c44fb0499b5245498752214978a404494d6eaf4940b5f648bfad1f487d7dca483bd71147a969a647a44d3947989971476d8aaf4769244146f8474e46d9fd76465db2ef463ca7d645ec42b745eb319d45d63c9845cd172e45b6711845ae052b45a5e830459be4e145701e224557a464454f115845125af744e3171544bb0194448e9c83448677754479c384442f2b6e4421a80f43cfd02243bdc42543b78a8843a5743a43a1de0c433fa33f42ed00d242a7b765428dfa8a41c446984197cdb1419260b74183cd8d41817bd4
  | 6, 7 => 0x5a7232805a545ee25a2dc1cb5a2cc3f45a22c19f597b5805592a4abf58c2049758bcfd23589b9a1a5896ffd45864b340582e775e5824f76e580bc57558048aff57f9a6c757f05d1757c88997578794ff5785626656ea9adc56e5f14b56d50a2756ca67325664e713564724565629f485557784d655215ad35511616d54b718e253ddd8b053a08b6b539f2d055391b86c538a35da52b7de0e52b0740e522c2f29520d5c24518ce16f518aa9a550fcb6f250891df2507c18da506d52fe505de6e35039de7b501773ce4fc1be7a4f82cb864f5a6fd74ecd1a174ec6e29e4dfc4dfd4de48f124d8440ef4d4c66a74d1dfa294d0678c84ce69ba94cad02654c7d4818
  | 6, 8 => 0x6a4ef8b069fdfe6a69db693d68a775fa689eda766821124f67a1484c6785dc5d6740f297673f7ebd6724a555670fc654659009a46539ae4665033ab064ef0a7e64dee937644c16fc6415575463e8e7d063b20ec36383c8326365f149632432d4631f464862ef45bf62d8cb5d62d575d962cd139662b810eb628562b16257e376622d70af61c7ce9d61b265a16175c9e8611c9e3a61113cc260f82c4760f0271e60c081b760956ca7602cf47e5ff2ebbb5fc3552a5fb2627c5fae7b465f16df6a5ef79c135ec6a52c5e5c21de5dd275755dcecf725dc250ec5cfc81f05cd1fa5f5c70547a5c59c8585c2df5455bc465f75ba4f13f5b45a6f85b10ffe25ac1f24f
  | 6, 9 => 0x760b20f2760633f37603a2dd758c4baf7574ca91755c77a175580d3b754b623c75346f6c75319faa7508c42d74867f4574391d8f7432232573cb3afb736c3eab7344af81733b1c33732e361473241c6272d87a34724a28ca7244ecfb723ff34271faf6d871deedd171c71b6c71a0c8457183ab2f715db15b715da114715349d8714b609870f57a3e70b75d1f703bd3727001ac806ff14a9a6fe5d5ef6fcecbca6f9933846f0c3ede6ef5db166eefbaa06ed9c95b6ebb12366e949cb06e6a04f06de80b696dcb66586d96c7aa6d89a1566d19a2926d11c6576cc4acb16c6f73a86c5e9d666c195fe56c11f35b6ba3b7796b69aeb66aca05646a74f2846a5a9aa1
  | 6, 10 => 0x82771924825b8c1e8208b7c0820143b2819b4b08817986fa81684513811b1fa880f5fc9980ad4d1480a2987a804efc0c8041186a7f9e142e7f80bf6f7f5b88137f0a86f57eed42a27ec15c8f7e8081947e78e3fe7e6b005c7e09b8877d9e80da7d9567e67d7f8f387d76b7087d760ca77cf49cf17caf70637c6b304c7c5a51ca7bd078cb7bc583277bb3936c7baaeb9d7b62a7bf7b5f831c7b35a4047acc2fde7a98c0657a6fc3027a666c3c7a46f2167a2be2bb7a2269da7a05332c79e743ee79a44cd9798360047976ef16796125a87910bfa078e67d3978b944807834c39577bb5590779a8f9a776a2b53772d50a8767b9863764d3db5763516b6762b9969
  | 6, 11 => 0x8c6185ee8c5265bf8c50b5c68c0b847c8bbd288d8b7cec768b7197cc8b5be9dd8b34a47b8b3305c98ac8737d8ab2318f8a7a9db88a34afee8a0a542789d75f6489c7895789a3748f897d0b8e8969485888e97e5588d6051288b703e6887ad664883d2e4d882c496a87846d87873bc9f4871a86e486eeafff86e5af2086baac79867b4f918669f43a8619a83b860042dd85bc2eb1859c5ef3859b2116857bf6278577d885857534288534d07984fccbd184c9baf484b9a89384b1a36a8498e7e78478c23d84689b4d844d313284075be383f14b3383b6318783a89c8883924dac836fb0fb8341e6cc832df6f88311ce5582f3bceb82cc14a7829ec2148285088f
  | 6, 12 => 0x984f4b6e98075cab977621a497680ef196ff863396d481b8967933609668873295e9fdcf95cbfc5595bdb7e295bc737e95a6469b9582b19295225003951b02e394e7b02b948253399419aea4940116c0936d2990935f6e71935aafd0934f2dc49347c939933339f8931980a792f9ae4292bbc7dd920a19959200120191d7069f91c3067b919631ea9180cfe5916748739121ff0691111a2390fb286990acb615905f625d9003d8178fa573e08f6a7ab58f648a5d8f4be6f88f468a9e8f422b598f2a5d038f176e2d8ef96b888eeda6768ee513968e8f081c8e4e62f08e26e5f78e150a0a8d807e698d7f7abb8d7584e38cd3a2d48ccae75c8c851cd58c848aed
  | 6, 13 => 0xa4e8a56fa4461e23a4374f60a406231da3e292d5a3c7f93da3aa8a42a3a74f86a37295e4a32b617aa32156bba2e693aba2dae39ea2b19d7ca2033cf7a2012ffda1fee3aaa190e44aa15b6acfa14b3eada143d813a120bd85a11d0016a0fdb8f1a0c6eeada09d1fd1a06ff038a01e7b809f91f5179f67cab99f4d72d69f439daf9ed629319ea6c2f29e796cc19e7204bf9e62a20d9e2dbe589dccd3d09d1ecbc39c33cacc9c224ca49c18e74f9c029e899beccf3a9ba41e079b6f6d719b6995939b5bb1f19b57be799b52b2589b3c76da9b1a9d6d9a3c86029a28e19299c7175d995be1e199428cac99179fc898f5ebb898dd0cfe98d0b39298999b3d985f075a
  | 6, 14 => 0xad8c35dead81abe0ad818e10ad5eb34bad4ca7d7aceef7fdacd99b96aca39ab9ac8c203fac671d8fac3c988dac2bb3aaabe61769ab94a992ab8e7ab3ab6e7098ab6b67d5ab5d2e1cab528a30ab4f9e0faade6832aab60831aa9b79a9aa9397d0aa939139aa4ba25eaa4adaf9a9ffad1da9fb6aa9a9dbad5ca9bd601aa9bb98f1a902b10ca8fc3611a8ca7341a87daad0a84c9b72a840ecfda836e608a832ed7fa82bb8c1a826a19ea8255610a8251c4ca7c8618fa7c38a13a7b0e629a7a2f9dda76b4f4da750f76aa71e1e33a70aed3fa6ea49e5a6d7c214a6768364a6716861a65c5f93a655fa48a63ffba9a60b524da5cc4276a59a5c9ea56dac4ea4eccd03
  | 6, 15 => 0xb9a7955bb9720104b966479fb9653685b95247afb91fed18b8b8baf5b8a2345fb878f4a0b867554fb84f911cb80fdac9b7beecdcb788427ab763de43b703ac90b6eb9488b66e7038b6187b80b601d15fb5dcda02b5cf4292b5a0a8acb54b0e2ab541d441b53b688ab533f09fb469308db40a363cb404d9d9b371f52cb369e4f5b334208fb2fde186b2a00218b2454cc9b23f27e3b2295fe2b228dffdb2003480b1e781c5b1c9a275b1a7c4f6b194ccd3b1627b89b13c9edfb0b62913b0af902bb0502006b03b1c5fb02a2632b0041179afedb434afecda51afd73875afbc92cdaf9698f9af81c9c5af4f6175af0db67aaef48215ae7a07f8ae6c4ac7ae341a2e
  | 6, 16 => 0xc660c4d6c6456ce1c614d73bc603f258c5f72918c5f6023ac52d6e65c51c6a56c5159308c4d7f9a1c463bb14c406c3f6c3fc8378c3ef848ac3d7ebcbc3cecc72c3cb228bc3b8384fc393d79fc390b2f0c34137aac3248b03c30b3a03c2e3783fc2d474bfc2aec2d5c1fd94bec1e98dd2c1c0d374c1a5528cc19cda02c1438dfbc0c5fa01c0c020cbc0b000c2c068c43ec050b0ecbff74d00bfc27170bfb9dd08bf2ee437bebfaa2fbebd2cbbbe857965be3bf042bd015709bcf80b4bbce537febcb1cb9cbcaf6157bca3e7fabc5e719abc17a59abbf07120bb61a7a0bb37a523bb1e1937bae78f97baa52b5cbaa417eaba839583ba760891ba0e68efb9cda9a8
  | 6, 17 => 0xd0f7e362d0973915d0654eead00fdd70d000bef7cf5ce3dfcf5b6342cf104267cef660d3ced7efedce9c09acce766a17ce2e0464ce0776eccdf2ef4bcdaeeba2cd84ce96cd56adafcd4223a3cd021b4ccc7d1510cc3c097fcbdb705fcba2641dcb975c33cb647629cb5b9707cb1fb958cb1a2b04cb0efcc3cb03cefacad7f953ca446c1aca33ecfcca285eb4ca011952c9d5a47fc9ccce99c994d17bc98ce79ec96d8c19c8e35df6c8dd3f94c8bad58ec8b38556c8a417edc89d7b8fc88028c4c85246a6c83f717cc8357b33c81312a9c80c58dcc802f5cdc7d9c888c7cf6b27c7a4e5d5c794af50c75cace6c7581aaac7230208c6fa342cc6e378b6c68a8c93
  | 6, 18 => 0xe08bcb3fe054a0c7e0431105e01fc44de017b384dfd42396dfd0b776dfbcf95bdf84264bdf20c8d0def4a904deb0384fdea40e09de50c2b5de3a34dcddc337b2dd71a4dadd580b4fdcb029fddc90cb08dc63b97fdbbbfa10db2919a1db01361bdae9d0aadae8ae8eda8c7f0bd9c33733d96efa81d90b1697d8ec8c0ad8cca263d854acfdd78489b0d73b93ffd732ea92d6d828a2d636b048d5c3afe4d5bb2f15d58fe12cd5881eb6d5729a07d4f28896d4c47cd6d4b21afed44946e2d43a869fd42b4bffd4283aa2d3f8399cd33c00f7d2d9b452d2bc36f4d2b65212d2746b7bd23889ebd2303464d222218ed2038e73d1ddd35fd198560fd1793065d15b7c90
  | 6, 19 => 0xebc3691bebb2e6e3ebacee1deb9e1ad9eb6474eceb5aa787eb2ecc85eb169518eac3e854ea90c059e9bd95f2e9827d08e95e0499e93527ebe92b2b22e8eeefcfe8ce8d80e85bc3b8e807bb1ee7e8fe4ce7e42d54e7d82b47e72b30e1e71abdcee6f82d98e6da59fae6b3bce3e68f2b45e664a05fe65553bee6527f1ce5ee6b45e5d3fff0e5933245e5877c0ee57aa2cbe558f2b9e542f83be5243a57e50d3a86e4af6b02e476582fe458c67ce3e26edde3b93d05e37a1297e3672bb8e33999ade319d0ffe2de9862e2cae4a0e2c5e4e6e2ae4011e2a22ed1e253cb3ae1abb9bde17ef874e17b1b18e15d3e31e14b0c80e112c699e10d9320e0e275e3e0a73a57
  | 6, 20 => 0xf5ece40cf5dd3d9ff59f4fabf571d971f549d645f52542cff4fcbebef4e87bcaf4a3d026f4468a17f421cbc3f41d9398f3f7756df378519af36d449cf353e2dff32691cef31a1c8cf3181916f30425ecf2a9e7a4f271d091f21f4530f2099ea7f20136dcf1c73106f183bd6ff0d596b7f0d41a31f0cfaa24f0aa7ab3f0939f61f0666687efff8e87effb4bc5efa703a7ef8cabc4ef8bcdfbef12d323eeddbb15ee58d852ee58be30ee297679ee12c54dee0d2566ee090b10ee05fc0dedf20b3fed9720cbed95177bed7e275fed454e83ed1e51c1ed1a0d09ed06850aed04f324ecfd23f0ecb2ef96ec7303baec5cb949ec452a34ec41d777ec1879e4ec127ce9
  | 6, 21 => 0xff4be028ff0316fafeff5658fee319e4fecb1094fe842064fe6faf54fe30dc64fe188e5cfe035558fdf4a2a0fddb6aadfdc1c2cafdaefc54fd93ab53fd90beb6fd76da79fd6e64c1fd5cace3fd03f230fcf71076fccebbc2fcae0856fc91d61bfc697111fc6939e5fc02cecffbe5dfa4fbada986fb7bd62efb062e18fae848f5fad792e2facfb439fabfb2e6faac8760fa9321d7fa34b161fa1b5c1bf9fa5aa8f997bd61f9963cc4f98f4b6cf9695198f903a508f8fd18b4f8ea3feef8d39dbaf7c28bcef7aac0bdf78b280ef7751f32f760f6a9f7519e39f707d571f6b5bc52f6af865bf6ad0987f69a08d6f68924aaf63bfaf0f61649e1f6045146f5ff2455
  | 6, 22 => 0xffcabaaeffc21017ff949e93ff7c78a0ff66d6c4ff63888b
  | 7, 0 => 0x140ddc3213ec0a3313cb5eb413b478a2131d3b5412cd736512895f39122bc8a911f546a611c9fc59116979de108cbea2106602d21038dfc10fb8102d0f88aeee0f52f7e70ef521b50ecd7e060eccb7400de1f81f0dbed9ef0db6ae630db3a33c0d359d660c56f7340c11c00d0bacb27f0b8bbf6b0b8161930b5d6d290b54aaed0ae68dfb0ae213d90a6e47250a5133e10a4a180909d73f8709d69a7109c8d28f093db6800801277907852a5a07540f0806d9735906d33f7405a02dba058c8cb80544cdf60499b2c1046cf47e0451cc9a0402104d03be3f610396e73d02fbbdeb02f5fddb02c7e1c601dd076b01c0cf2f0122554d00f97fa300f26ece00e84b5e
  | 7, 1 => 0x23bebf2123a42b1a2358f6eb22f2b39022d42c94225227cd2232fccd21f40ce02136416c212bd53220bd10b42029837b1f601c511eb180c41e586d1a1dbf2e791db36f6a1d9a46a41d0c61251c9e7def1c7f660e1c4478291c1160c61c02e4e51bebd8d51b9b06e31b96e8611b7dd38d1ae554351acafc521ab4d5741a507ec01a28899f19e4b47719b15e681983ef5b196939d2196926bf19570811194d07b418b98c20189246be186b8f5c17c5189417c2485d17b1544817a485a01780280516ed244d169ad4dc169873f5168319a4167ebc1d161ad833161a6e1f15303b881512820214c25be714b7efae147be17a147387c814445611141f8fdd141724b9
  | 7, 2 => 0x3a2919be391c69b53889bf72386dc67538495668376a4f69375c328c35db2393358f846f35895b04358261573578c84e35736564352ef43834d1c21a34bd92e333ac494933513a60333c765832c96d1e32c6a5cf31dfadd331c32ec331b30d7c315f0dca313507a630c2219f30bf5dbd30b17a1b30a94148301873803015b40f2ff00c9c2f1086872ee5f83b2eb1aa0b2d6782ad2cfda1512ceb381e2cc710002c9d909e2c8c60822b5379482ad2a9b42aa950482956deea292e66d928f2496d28a5bcb426ebfa1426c74c0626b609292664b321257200952564f23a2563fe192538d78525029ba324f1d90e24c4815c242a74e0241a19e723f62a9c23ca24ee
  | 7, 3 => 0x4c1adfbd4c1021324b8b4c2a4b550f714b0d465449d837ae48e4e5c048bfad1f48be36e948bd6fe848a30f48480f820f47e5621747c09368479295b9477294e646f3f1d646e757da46d9577146cd9c50463a0f1745d1eda145a5e8304541e848452bb7f645125af744aae8624433319843cfd0224389e25842a809fe424b4c73419260b741817bd4417604ab4125de8a40fd5c89409f8ab4408d4406400015073ff9b6cd3fd89f2f3f5575473f1911403f11611b3ef2c9303eca17bc3e51fe3b3da2639c3d7b1e3a3d4b1aee3d084ce73cc117773c5cd0913c2d8a3e3c0f54cb3c05e1c63be83f2a3bcc4b8e3ba453603b9517d93aefec363a9cdd1a3a43de83
  | 7, 4 => 0x5fecffb25faaa4325eec2d245e4f53365e4e7aea5d017f515cfc81f05bcd8fcd5b8b47325b1760205ab5abb15a910ab55a7232805a2dc1cb5a24f22f5a0f56b159bf3e13595bb8d458c7da5458bcfd2358871ddb57c4634856713ef9563d6c9d560409b255fdc57d55e7a0d6559741d6555e780a54bb11625391b86c538ed0be537f76e65310cae852fb438552b23514527d3daf526f455b52652dd551b439c45164663951529dc450d632f750c1bb7d509f8ca3509cfade50429db55036a980502e2e444f85907a4f2308104f1c75a54e7e3e764e31041e4e26b9014def43ed4d90f8004d2f3c8a4d2885244cfebf194cd3f7294cae6cf64c8d80f44c50a0f3
  | 7, 5 => 0x73ba132f739f2b397278be2071e530e771e3fb2171cfa26f71631f67711403f86f7a8d556f36b6b86f1f7e7a6ef5db166ee55b736d7b8cdc6cb455396c96dad26bf88c416bee9c076afb3f026ad542766aae48df6a75398c69fc3c1a69da458569904ec96986998d69415288690b0d3968f8c50e68e6a66068c0f37f686021f667e36ec2679e3ab8679b211f673423ef6722ad0067108e52664a2e4d6640f86d660e5a6c6608c41365be9174655e0be165508c2c64bb1a68644d15206438425e6430b85d63ff7f4763d8096f6285b1696257e37662125aeb61d2dd3a61b0ce8d61279f2a60f82c4760c081b7608a602b603fd012602cf47e6013f4556001d5a7
  | 7, 6 => 0x895dd9a188c8f8608863d05b878389bf87263362871dd38d861a5c81860042dd85db428985cf5b4385b3ccb185a3bc0f859d96c6857f377785203f78851f22be84fccbd184d2c17584b9a89384689b4d84135e9584013fe783b31a7d83490ab0831991368302b3d682e694cb824f20f6824ebd76821d710e8208b7c08201726981684513813e6f728128f3f380b185228077f719804dee4d7f2d59fd7e4db8a97dd7bdf57dc3c7c37db3707d7db0481d7c3a52057b7c8fb07ac3e1087a98c0657a5ac6337a05332c79ff8fe979fc07f679e86cae795af53878e4f5a278ba6f2e77cbd182773a3b4c770282c076cf8eee76abcfae76a6ae13764d3db575a33707
  | 7, 7 => 0x9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a7f96a99a31aaa69a00e6e399d4553f9972845b98fd6fd798a6ec6897e4107297941ecf975031b796f519d9966e67f09668f5c095feb81b95ed985c956af0e495546bd094ffe11f94ea215094dbd1b494acc9529492ddb2947f4d459437159c941af6919353153f92c42ceb91ffdd0791e23aae91869cbe911bcb6190dec3a290943691902d5b0c900cc7b68ff96af68f8b65ae8f0950aa8ee513968ed4acb68e82677f8d8425078cac4f718c97eb368c8c40a78c6c5e0d8c0b847c8b9a7c8c8b3625d88b33f1af8b3305c98b1d15ca8ae474e18ac1d3288a89889189cc6f6c
  | 7, 8 => 0xae08364cad7136f2ad4ca7d7acd99b96acab5189ac911da0ac584a90aba7945faabb0592aa7319c3aa6baa8baa454a00a9ffad1da9bb98f1a99d0106a9536d8da8fc3611a8aceb64a88cec01a888922ba832ed7fa7de7870a77db8c7a77550a7a6ea9da8a6ea49e5a6bea662a64e8b36a5ef21d7a5dd0329a59a5c9ea5937c4ea55b949ea54975f0a42a80b8a4234630a3dc3944a3bebdf8a3ac4ce7a396f37fa304b735a27129fca1f4e361a0c6aa12a07a6a93a06ff038a039bc45a022680c9fd23c049f57d0349f439daf9e796cc19e626cf09e60f45a9deb9d439de491ff9dd97e959dc0a26d9cee05e09ce2885c9ccdfc249ca6bdbc9c4ff64e9c33cacc
  | 7, 9 => 0xc18ac36bc182a07dc181f24ec169a7a0c11b76cfc08ae272c088584ac0716189c0701b3dc060a091c02871dec026c9e4bff74d00bfb0bb14bf75efa6bebd2cbbbe769f18be620e8cbdf4d4f6bd15572dbd015709bc327097bc1d1430bbb7e986bb5f66ffbb389c78bae78f97bab4727aba47a138ba11faf3b9daa94fb9653685b95ca379b91fed18b8db3bf4b8b93da7b7f96484b7eab95db7aa7e56b7794bf6b749d50ab6e02c80b5e0fc76b5c668b8b4552c9db40748eeb258d772b2383e46b19e29acb1838f47b158ad0fb14a7c74b0bd8805b0b62913b0b06ff8b03b1c5fb0316723b01ce2bfafe37ca7afd73875af99e6ccaf359018af0a244eaef48215
  | 7, 10 => 0xd5caa58dd50030ebd4b5a9d7d45c4130d43a869fd3bd1fd5d35f5289d358ca24d2cbc550d2c7c583d2b37aa2d2925225d271ba71d2598addd24ac501d175aa0ed111535ad0bc3a17cff609b7cf1a6defcef2f817cedaf033ce16f6e3cdef810bcdc8ba32cdc54d36cd52d7cdcc3c097fcbdb705fcb78c448cae5370fcad7f953ca94fea2ca446c1ac9d81675c9ad816cc98e47ffc972257ac90dcec6c8fabac6c87c4895c8357a45c82a4e78c7abb727c796c13fc75b6fd1c708d5a6c692210fc68acfd0c66c1ee5c5ca4838c58557c3c5825014c4cca2acc43bc065c41fa15ac3d7ebcbc3827a75c3753fb4c3101f35c2d474bfc2a56d3fc2157f87c2100ade
  | 7, 11 => 0xea5d0618ea57a2c0e9e3dfc4e9a376e3e9877a69e9430aa7e8f3ed30e8a202a5e7baf5ffe78c552be7311744e72b167be6527f1ce604fcffe5f93c5de5f2c308e558f2b9e50d18f3e45de151e3412cc1e2e2b38ee2a22ed1e2760958e1f09bdde1edd638e183f5d5e173acfee10d9320e010dfbadf890945df1b03fddee0cbf0de7c5035de53bb01de355179ddb2f137dd44ebefdd3b2710dcf66048dccedae9dc851221dc06615adb7c6105db4ac3addb2c04c2db27b5cbdb1575efdae1e332dabcacbbdab6ff36da2371fdda067d68d982c8fbd97c8480d916e5cfd80e38fad7fdd228d7c3a15ed71460e3d6a4388cd673bc16d6363344d5f72ec6d5d1e85e
  | 7, 12 => 0xff0a3806fee73185fee14d72febb539efe971ab2fdf7bd66fdf4a2a0fd76da79fcf71076fcd4c3e5fcbe9363fc4e4806fc327fb3fab21684faa3a2ccfa4e329afa359d84fa34b161fa02b812f9ef9b5ef92dd199f8ec2452f8037aa5f75ba0adf61649e1f5ccb364f582bca8f542c7dcf4fa5cf0f46969daf3caa704f3b2e47ff3181916f2c3d571f1dccc71f183bd6ff0ef3257f07125e4f071128bf05ab396ef2e9b0fef2e4d3def1c2e8feeca28f2ee18b783ee12c54dedacebaced876edbed69ac1eed6973f8ed1e51c1ece046c1ecdb2a90ec663512ec4ae460ec43e29bec01c0ebebf3dd49eb5f51f7eb406b8feace13c6eac36ef1eab44034eaac3b0b
  | 7, 13 => 0xffcabaaeffb3f673ff731af6ff123350
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f582bca8ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b91fed18b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423f5575473ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffcc000000000000ff00ff00ff00ff00f0f0f0c0f0f00000aaaaaaaaaaaaaaaaffff0000ffff0000ffccffcc00000000f000f000f000f000a080a080a080a080
  | 0, 1 => 0xffffffff00000000ffcc0000ffcc0000f080f080f000f000f0a0f0a0f0a0f0a0aa00aa00aa00aa00aaaaa0a0aaaaa0a0fa00fa00fa00fa00a0a0a0a0a0a0a0a0
  | 0, 2 => 0xf0a0f0a0f000f000ffccf0c0000000000000ffff0000fffff0a0f0a0a0a0a0a05f5f5f5f5f5f5f5fffccfccc00000000ff00f000ff00f0000fff0fff0fff0fff
  | 0, 3 => 0xf0c0f0c0f000f000ff00ff0000000000fffff00000000000cccccccc00000000ffccffccff00ff00aaa0aaa0aaa0aaa0fffc0000f0f00000f0c0f0c000000000
  | 0, 4 => 0xffccccccff00000000330033ffffffffaa88aa88aa00aa00ffccffc000000000ffaaffaa00000000f0f0f0f0f0f0f0f0eecceeccaa00aa00ffcc0000ff000000
  | 0, 5 => 0x33ffff0033ffff0f0f0f0ff0f0f0f0ccccccccccccccccfffff0f0000000003333333333333333f0f00000f0f00000ffff000000000000ffccff8800000000
  | 0, 6 => 0xf0f0f0f0f000f000f0c0f0c0f0c0f0c0ff00ff00ff000000cccccccccccc0000ffee0000ffee000055555555aaaaaaaaff00fa00ff00fa00ffccffccffccffcc
  | 0, 7 => 0xcccc3333cccc3333c3c3c3c3c3c3c3c3ffffa0a0a0a0a0a0f0f0f0f000000000aaaaaa88aaaaaa88ffccffcccccccccc555555555555555500ff00ff00ff00ff
  | 0, 8 => 0xaaaaaaaaa0a0a0a00f5f0f5f5f5f5f5fffff0000f0f000000f0f0f0f0f0f0f0fffccfcccffccfcccaa88aa88aa88aa88ff00ff00f000f000ccccccccc0c0c0c0
  | 0, 9 => 0xaaaaaaaaaa88aa88ffff0000ff000000cccccccccc00cc00ff0000ffff0000ffffffff0000000000ff000000ff0000005a5a5a5a5a5a5a5affff0000a0a00000
  | 0, 10 => 0xf0f3f0f3f0f3f0f3f0f0f0f0f0000000ffff0000aaaa0000cccc888888888888ffff0000f0000000f0f0f0f0f0f00000aaaaaaaaaaaa0000ff00cc00ff00cc00
  | 0, 11 => 0xcc33cc33cc33cc33ff00f000f000f000aaaaa0a0a0a0a0a00000ffffffff000000000f0fffffffffaaaaaaaaaa00aa00ffccff00ff00ff00ffeeaaaaaaaaaaaa
  | 0, 12 => 0xaaa8aaa8aaa8aaa80000ffcc0000ffccfffcfffcf0f0f0f00f0ff0f00f0ff0f0fffff000ffff0000aaaa8888aaaa88885577557755775577fffff0f0fffff0f0
  | 0, 13 => 0x33003300ff00ffa8a8a8a8a8a8a8a8ff00ff00aa00aa00f0f0f0f0f0c0f0c0ffff0000ffcc0000ffccf0c0ffccf0c0f0f0f0f00f0f0f0f00ff00ffffffffff
  | 0, 14 => 0xccccc0c0ccccc0c0ccccc0c00000000000000000ffffffffffff0033ffff0033aaaaaa88aaaa000000ff00ffff00ff00fffc0000fffc00000f0fffff0f0fffff
  | 0, 15 => 0xee00ee00ee00ee00ffccffccaa88aa88aaaaaaaa00000000f0f0f0f0a0a0a0a0fff0fff000000000a5a5a5a5a5a5a5a5fffcfffc00000000a0a0f0a0a0a0f0a0
  | 1, 0 => 0xaaaa5555aaaa5555a0a0a0a0a0a00000ccccc0c0c0c0c0c0ffffaaaa000000000f0f0f0f0f0fffffffa0ffa0a0a0a0a000f000f000f000f0cc00cc00cc00cc00
  | 1, 1 => 0xff0fff0fff0fff0faaa8aaa8a0a0a0a0fffff000fffff000fc00fc00fc00fc00ffffffcc00000000ffeeffee00000000ffffff00ffffff00fffcf0f0f0f0f0f0
  | 1, 2 => 0xaabbaabbaabbaabbffccf0c0f0c0f0c0fcccfcccf000f000afafafafafafafaf0ff00ff00ff00ff0ffffaaaaffffaaaaaaaa0000aaaa0000fffff0f0f0f00000
  | 1, 3 => 0xaaaaaaaa55555555ffaaffaaaaaaaaaa00ff0fff00ff0fff0000ffffffffffffffccffccffcc0000ffff00000000fffff0e0f0e0f0e0f0e05544554455445544
  | 1, 4 => 0xffccccccffccccccf0f0f0c0f0f0f0c0ffffffccffff0000f00ff00ff00ff00f00ffff0000ffff00f0f00f0ff0f00f0fffccffc0ffccffc0ffffff00ff00ff00
  | 1, 5 => 0xf0e0f0e0a0a0a0a0fffff0f0ffff000055aa55aa55aa55aafafafafafafafafa9999999999999999ffeeffeeaaaaaaaaaa88aa8800000000ffffaaaaaaaaaaaa
  | 1, 6 => 0xcccc8888cccc88880000ffff0f0fffffffccff88ffccff88ffccaa88ffccaa88c0c0c0c0c0c0c0c00f3f0f3f0f3f0f3fffffffffff00ff00ff00ff0000ff00ff
  | 1, 7 => 0x5050505050505050f0f0f0a0a0a0a0a0fffffafa00000000aa55aa55aa55aa550033003300330033cccccccc88888888ff00f000ff0000000f0f0f0fffffffff
  | 1, 8 => 0xffffa0a0ffffa0a0a0a00000a0a00000ffccaa88aa88aa88ffee0000aaaa00000f0c0f0c0f0c0f0ccccccccc33333333f0f0f0f0a0a00000fffff0f0f0f0f0f0
  | 1, 9 => 0xfffffffff0f0f0f0ffccffccf0c0f0c05555aaaa5555aaaaffaaffaaff00ff00aa888888aa888888ffaaffaaffaaffaafff0fff0fff0fff0ff88ff88ff00ff00
  | 1, 10 => 0xeecceecceecceeccfff0f0f0f0f0f0f0f000f0f0f000f0f00f0f0f0f0f0f0000ff33ff33ff33ff33aaaa8080aaaa8080ffff0000aa000000ffffffffa0a0a0a0
  | 1, 11 => 0xfcfcfcfcfcfcfcfcccccccccffffffffffff0f0fffff0f0f0f0f00000f0f0000f0f0f0f0f0f0ffffeecccccceeccccccfffffffff0f00000fffffafafffffafa
  | 1, 12 => 0xcccc0000cccc0000ff00ff00ffffffff00000000ff00ff0000ff00ff00f000f03333333300000000aaaaafafaaaaafaff0f0a0a0a0a0a0a0aaaa00aaaaaa00aa
  | 1, 13 => 0xffffffffffccffcca0a0a0a0a000a000f080f080f080f080aaaaaaaaafafafaff0f0f0a0f0f0f0a0ff00ff00cc00cc00cccccccceeeeeeeeffffccccffffcccc
  | 1, 14 => 0xffccffcceecceecc00000000ffccffcccfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0cf0fff0fff0fff0ff3333333333330000ffffa0a0000000000333033303330333
  | 1, 15 => 0xff00ff00ff00ffffa8a8a0a0a8a8a0a0a8a8a8a8a0a0a0a0000055550000555533333333ffffffffeeee0000eeee00008888888888888888ffffffffffff0000
  | 2, 0 => 0xffa0ffa00000000000cc00cc00cc00ccffccffccffccccccff00ff00ee00ee00a8a0a8a0a8a0a8a0afafafafaaaaaaaa0000ffff5555ffff5555ffff5555ffff
  | 2, 1 => 0x555555550000000000000f0f0f0f0f0fffc0ffc0ffc0ffc0a888a888a888a88833333030333330305555444455554444ffccffccffc0ffc0ffffffffcccccccc
  | 2, 2 => 0xf0f0f0f0f0f0f0003333333330303030fff0f0f0fff0f0f0ffa0ffa0ffa0ffa0a000a000a000a00000000f0f00000f0f3333333333003300ffffffff55555555
  | 2, 3 => 0xffffff00ffff0000ffffffccffffffccffffffffff000000ffffffaaaaaaaaaa0f0f0f0f00000000ff00ff0fff00ff0feecceecc00000000ccccccccffffcccc
  | 2, 4 => 0xffffaaaaffff0000f8f8f8f8f8f8f8f8aaaa8888aaaa0000ffffffffaaaaaaaaffff0f0f0f0f0f0ff0f0f0f0f0a0f0a0ffffffffaaaa000088888888aaaaaaaa
  | 2, 5 => 0xf0f0f0f0f0f0fcccfcccfcccfccc0000ffff0000aaaa5555555555005500afaaafaaafaaafaaeeeeeeeeeeeeeeeeff33ff3300000000f5f5f0f0f5f5f0f0
  | 2, 6 => 0xccccccccffccffccbbbbbbbbaaaaaaaaddccddccddccddcca0aaa0aaa0aaa0aaaaaaaaaaffffffff00000000aaaaaaaa00ff00ff55ff55ffff00ff00ff55ff55
  | 2, 7 => 0x555555555f5f5f5fababababababababffff0000fafa0000eeeecccceeeeccccf0f0f000f0f0f000ff00ff00a000a000ccccffccccccffcceecceecccccccccc
  | 2, 8 => 0xaaaaa8a8aaaaa8a8fffcfffcfffcfffcaaffaaffaaffaaff00aa00aa00aa00aa00550055005500550f000f000f000f00ffffffff00ff00ff00ff00ff00000000
  | 2, 9 => 0xffffffff0000ffff0000ffff00000000f0fff0f0f0fff0f0f000f000000000000033003333333333fffffff000000000f0f0f0f0f0fff0fffffffffff000f000
  | 2, 10 => 0xffccffccff88ff88f0f5f0f5f0f5f0f5ffffffff00330033ecccecccecccecccffff8888ffff8888f5f5f5f5f5f5f5f5ffff5555ffff55555555000055550000
  | 2, 11 => 0xccccccccccffccffafafaaaaafafaaaacfcccfcccfcccfcccccccccc0000ccccc0ccc0ccc0ccc0ccffffffffaa00aa00f0f0f0f0ffffffffffcccccc00000000
  | 2, 12 => 0xa0a0a0a000000000000000ff000000ff55555f5f55555f5f0303030303030303ccccccccfcfcfcfcaaaaaaaaaaaaa0a088cc88cc88cc88ccfaaafaaaaaaaaaaa
  | 2, 13 => 0x555555555555ffffaaffaaaaaaffaaaaccffccffccffccffffcceeccffcceecca0a0a0a0aaaaaaaa00ff00ff00ffffffcccc8080cccc80800000000000ff00ff
  | 2, 14 => 0xf0f0f0fa0a0f0f0a0a0f0f055555555ffffffff3333333322222222ffff0000ffaa000000ff00ff00ff000000ff00ff0fff0fff0000ffff00ffffff
  | 2, 15 => 0xffffffaa00000000aaaaaaaaa0a00000f0f0f0f0e0e0e0e0ff00ffffff00ffff0000ff000000ff00a0a08080a0a08080ffccffccffffffffcccccccc00cc00cc
  | 3, 0 => 0xaaaaaaaaaaaaffffff00ff00ff00aa005757575757575757ff00ff00f0000000aaaaaaaaa8a8a8a8aaaaaaaaaaaaaa00aaaaaaaaaaaa8888ff00ff00ff00cc00
  | 3, 1 => 0xf0f0f0f0a0a0a0aa8a88888a8a8888855555555505050500055005555555555ffff0000fff00000fafafafaf0f0f0f0aa80aa80aa80aa80aaaaffaaaaaaffaa
  | 3, 2 => 0xff0cff0cff0cff0cffccccccccccccccffffa0a0ffff0000aaafaaafaaafaaafffaaaaaaaaaaaaaaccccffffccccffff0000cccc0000ccccff00ff00ff00f000
  | 3, 3 => 0x3333222233332222feccfeccfeccfeccecececececececec8080808080808080ffeeffeeffeeffeeffccffccfcccfcccffff0000ffff55550000f0f00000f0f0
  | 3, 4 => 0x555f555f555f555f00000000fffff0f0ffffffff00000f0fffff5555555555550f0f0f0f0fff0fff0f0f0f0f5f5f5f5fffff0000ffff00ff000f000f000f000f
  | 3, 5 => 0xccccccccddddddddfffffcfc00000000ccccccccccccffff000000000000ffff55ff55ff55ff55ffff00ff00fa00fa005555505055555050f0f0f0f0f5f5f5f5
  | 3, 6 => 0xcccccccccccc00cccccc00cc00ffffff00ffffff0000aaaaaaaaaaaa003300330000000000000000f0f0f0f0aaaaaaaaaaffaaffaa00aaaaaa00aaaa
  | 3, 7 => 0xaaa0aaa0aa00aa000000ffff0000ff00ff88ff88ff88ff88ffff0000ffffffff00000000ffff0000ffff00ffffff00ff00ff000000ff000000aa00aaaaaaaaaa
  | 3, 8 => 0xfafaf0f0f0f0f0f0ff55ff55ff55ff555500550055005500ff00fc00ff00fc00aaaaaaaaaaa0aaa00000000055555555fff0fff0f0f0f0f0ffccff00ffccff00
  | 3, 9 => 0xfcccfcccccccccccffff0000ffff0f0fcccccccccfcfcfcf5555777755557777f0f0fffff0f0ffffa0a0aaaaa0a0aaaacccccccc0c0c0c0caaaaaaaaaa000000
  | 3, 10 => 0xaeaeaeaeaeaeaeae00ff00f000ff00f0f0f0f0f0a000a000fff0fff0ff00ff00fafaf0f0fafaf0f00a0a0a0a0a0a0a0a11331133113311335454545454545454
  | 3, 11 => 0xff55ff55555555550000ffff0000f0f0f0f0f0f0c0c0c0c00000555555555555cccccccc80808080aaaaa0a0aaaa0000cccccfcfcccccfcfffff0000fcfc0000
  | 3, 12 => 0xccccddddccccddddffff0000eeee0000fafaaaaaaaaaaaaaf0f0f0f0f0f0a0a0aaaaaaaaa000a000dddddddddddddddd4444444444444444fafafafa00000000
  | 3, 13 => 0xcc00cc0000000000333333003333335550555055505550ff00ff00ff0fff0faaa0a0a0aaa0a0a00f0f0f0f0f000f00fcfcf0f0fcfcf0f05555555555ff55ff
  | 3, 14 => 0xaaaa0000aaaa0f5f0f5f0f5f0f5ffafafafaaaaaaaaa0f0a0f0a0f0a0f0afcccccccfccccccc0000333300003333faaafaaafaaafaaaff00ff00fc00fc00
  | 3, 15 => 0xaaaaaaa0aaaaaaa01111111111111111aaaabbbbaaaabbbbff00ff00aa000000aaa0aaa0a0a0a0a0f0f0f0f0f0f0c0c0ffccffccffccff00aaaaffffaaaaffff
  | 4, 0 => 0xcccccccc444444445555555555550000fcccfccc00000000ff33ff33ff00ff000505050505050505ffffffff0f0f0f0ffaf0faf0faf0faf00000000033333333
  | 4, 1 => 0x3030303030303030ffffffffcccc0000fefefefefefefefeaaaaaaaa88888888fcfcfcfcccccccccfffffffffafafafaaaaaaa00aaaaaa0000ff00ff00aa00aa
  | 4, 2 => 0xffaa0000ffaa0000fcfc0000fcfc0000eeaaeeaaeeaaeeaa2222222222222222ffffffffcc00cc00ffffccccffff0000ffffc0c0ffffc0c03300330033003300
  | 4, 3 => 0xffffffaaffffffaaeeeeeeeeaaaaaaaafcfcccccfcfcccccfafaaaaafafaaaaaffffffffc0c0c0c0f0f0000000000000ffffffffffffff00ffffaa00ffffaa00
  | 4, 4 => 0xffffffff88888888ffff0000cccc0000fff0ff00fff0ff00fffafffafffafffa3333000033330000ffffcccc00000000e0e0e0e0e0e0e0e0ffaaaaaaffaaaaaa
  | 4, 5 => 0xffffcc00ffffcc00ffffffffffffccccf0f0a0a0f0f0a0a0eeeeeeee00000000ffffffffffffaaaafcfcfcfcf0f0f0f0fafa0000fafa0000ffffffffeeeeeeee
  | 4, 6 => 0xffffffffffaaffaaaa000000aa000000eeeeeeeecccccccceaeaeaeaeaeaeaeafffffffffff0fff0fcfcfcfc00000000fcf0fcf0fcf0fcf0fff00000fff00000
  | 4, 7 => 0xfffffcfcfffffcfcff00000000000000ffffeeeeffffeeeefffffffffffff0f0aaaa000000000000fffffff0fffffff0fffffffffcfcfcfceeeeaaaaeeeeaaaa
  | 4, 8 => 0xffffccccccccccccff00aa00ff00aa00ffaaff00ffaaff00f0f0c0c0f0f0c0c0f0000000f0000000aa00aa0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30580602100000801020154000030081102100000c02018144000030080104d00000c12044084000020380102100000c020201040000f0380100100000c02034044000030080102100000c020300b4000030080102900000c02024084000070180501100000c02004004
  | 4, 0, 1 => 0x160182a01102909c1e088045000030a02202d00f00c27004085000030040809900000c16004044000200782209500000c240040440000308c220850000801e07c0440000306c1e05101d00c060700850000f00c1b05100000c020041a4000190181801100000c0205c044
  | 5, 0, 0 => 0x3008220e43850000308c220700b5000030783707004500002038060d8045000290d4220d0045000330080608804500003018220b43250000f00c310b40850000f0380608800503c0309c1e08804603c0309c220040460000f00c3004408500002018220102f5000030182d0102e50002c0442a0b40450002c00c060202b5
  | 5, 0, 1 => 0x450183c0102b5000030080601044500002038060880850000f00c430440850000306c1e07c045000020182210815500003008060d84250000f0c001020155000031043c1000450000f018220fc0450000f038010b40850000f00c060f804500003008010100850003d00c060f02d500003008060883b50000f00c3a004085
  | 5, 0, 2 => 0x30085008804500003008060884f50004e0782213404500002080060880450000f00c3005c04500003008350880450000f130220b404500003008220043950000f038060d80450004b1282207004500003008060d80050000f00c060b4495000480183c0b40850002c00c060b4475000450183c0b40850000f00c060b4465
  | 5, 0, 3 => 0x1b078220101550000203806010445000030080615c04503c0312801070086000030080608813500029018560b404500003008180040450000f1540608854500003018220e4265000530183c0b40450000f00c1b0040850000f00c060502d500029018520b45150000306c1e08825500003008060f00850002c0182a0b4045
  | 5, 0, 4 => 0xa41e12822070046000290c0061480450000300822010385000030080610844500029018520b43950000201836010155000060882d0105c5000030182d0205b500003078221345a50000300859088045000030080908804500003160020182250000f00c300041a500045008060880450000000c020040840000f00c110b4085
  | 5, 0, 5 => 0x2018220201550000f00c3a01814500003008060d808500003008060140450000f0182d0106450000f18c060b408500003008060886250002c00c410b40450000f038060883b50000f018221082f500003008060886150006000c020040450000f154060302d50000f00c2217c0450000306c1e0880850000f00c5e0b45d5
  | 5, 0, 6 => 0x3078220106f500003008060886e50000f00c6d0302d500003008061b00450006b008060880450000f00c6a0040450000f00c5e0b408500003018690b40450000306c220106850000300806088675000020182201066500003194060600450000f038060d84250002c00c2d0203850002c00c060700850000f0cc06088425
  | 5, 0, 7 => 0x450f02d0103850000306c1e010445000450183c0700450000f00c060b47850000f0442a1dc0450004e078220b45a500002038220103850002c0182a1d8045000030c001020755000740080608804500003008060887350000f038060d8005000030882d01072500071008060880450002c0182d0107050000300822004045
  | 5, 0, 8 => 0x290d422070045000020382220004500003008221fc0450000f018360102f5000031f8060887d5000550080608804500003008061f0045000031ec0107004500003008060884750000f00c060b47a500002018041101550002c00c5e0b4045000030082210838500060008060a80450000301822010265000031e4060d8045
  | 5, 0, 9 => 0xf00c5e21404500002038220040450000f1a8060a80450002c00c061dc0850008400c061f02d50000f00c110b4135000030080602044500003008060881a5000290182d0108350001b0801e0880450000f00c820042d50000f0800607c0450000300822010105000030082201081500029018520b40450002c0182a0b40a5
  | 5, 0, 10 => 0xe018220102650000f038060d8085000031b4220707d5000030080608851503c1d00c060b40860000f018140b41550000f03806088625000032200201804500003008220044250000f018220b48750000f03806088615000030781f070045000030481108804500029018520b486500003008222004250000f03806108445
  | 5, 0, 11 => 0x8400c6d0882d50000f0442d020155000030083c00404500003018221082650000f080060882550000f00c060502b50000306c230880450002c0182a0b4085000030088c08804500003008060dc0450002c0182a0102b5000030a0060880450008b038060880450000322806088425000030086d088045000890084a088045
  | 5, 0, 12 => 0xe0182210875500003008060889450000f00c2d0109350000f00c110202b500003008060883950004b00c1b0880450009200806088915000030782207025500002088040e01550000300836010385000450183c0b4475000900a4060b4045000030088f08804500003008060888e50000f2344a0b408503c8d00c06070086
  | 5, 0, 13 => 0xf00c020040850000300836200045000030080608898500003008060889750002c00c30018085000030480608804500003008110880450000f038221083850004e07822070045000550187c0b47d500003008220203850000f00c960180450000307801070085000030900608804500003008410880450000307895088045
  | 5, 0, 14 => 0x30089e0182250000301836010265000290d4220b45150000f00c2d0209d50000f0182d1e01550000203806088395000551b4220b47d5000061482d0109c50002926c0608804500003078220705a500029018520d00450002c00c110b4085000020880101015500003008360040450009a018220b40450000300806264045
  | 5, 0, 15 => 0x3018220202650000f018a20b40450000e018360107550000305806088045000031043c0700450000f00ca10040450000300804110385000a000c02088045000451043c0b40450000f03822004425000450c0060f00450000300806030045000450183c0b4395000060880409815500003018220b49f50000300822004085
  | 5, 1, 0 => 0x300806298045000a501c06088045000030080614804500029018520102b503c2909c060880460000309c1e0880450000f00ca40b404500003018140b47550000f0383601038500003008060880450000f0882d010a350000f1c4060d804500003078371340450000f00c300040050002c00c060b45d5000060a82d0105b5
  | 5, 1, 1 => 0x3008010104450000f00c300040a50000f00c06088ab5000030442d02075503c0309c060880860000f00c140b43850002c00c060b40850000f00c060501c5000030c002004085000032a806088a95000a80a4061482d50000f00c300240850002c0a82d0103850002c0182a0700450000f00ca700408500029018520b4085
  | 5, 1, 2 => 0x3018041102650000306c1e08839500003008012cc0450000f00c110700850000300806010b25000b100c1e0502d50000f03836200045000032c0220b4045074030182207004600003008062bc0450002007822070045000030181e0501c50000f00c300300b5000ae0a4060b40850000f00c220b4ad500003008062b0085
  | 5, 1, 3 => 0x31b4222e87d50000f00cb90b4085000450182d010b850000f00c300040850000f15406088b750000f00c061f0b75000450183c0b4045000060f02d010b6500002018220e415500002038060880450004e078370b40450000f00cb50880b500003008060d83950000f2d0060889150000f03836004045000450183c100045
  | 5, 1, 4 => 0x2c00c300040450000f00c6d088b750000306c9e078225000290d4520b404500003008060600850000f00c1b030045000bd00c060b408500003008060880050002c0182a1dc0450005508c060882d50000f00c1b278225000030080607c0450000f00c220b4bc5000480183c0b40450000f00c01020bb50000300806088425
  | 5, 1, 5 => 0x300806088255000020380608842500003008060880a5000030088f0104450000f0c00e004085000030182230804500029018c10b40450000f00c111dc08500003088040e02650000f03806298045000c000c020180450000f00c300201050000300806088bf50002c00c061d808500003008010b40850000f00c062f82d5
  | 5, 1, 6 => 0xf038012cc04500003008c80880450002c114060b4045000291482d010385000030080600408503cc7018010b4c6600029018520700450000f03806010b250000f00cc5018225000c40080608804500003008062504450000306c1e08804500003008060e44450002c00c060b41350000300806010c350006000c02018085
  | 5, 1, 7 => 0xa800c020182250002c0c0060a80450002c0182a0b43950000300806088085000030880101026500003008cc0880450000f00c6a0180850000f038060d83950000f03806088cb500019008060880450000f00cca088215000033240200404500002018220101550004e008060880450000f00c6d0502d500003008060d8045
  | 5, 1, 8 => 0x30782208404500003008060885a500003008ca0880b50000f00c300181450000f00c3000413500003338060f00450000f038060884250000f018220b4cd50002c0182d020155
  | 6, 0, 0 => 0xf00c063542d01180003c030c0220044260000f00c062b01c02180003c030182d010d460000f00cd30182202180003ca8018220b41560000f00c060502d01180022c03018220b40460000f00c060882d34980003cd1018220b4046000d000c060882d1f580003c03008060880460000f00c060b49402180003c03018220106f60000f00cc90042d02180033c060f02d010156
  | 6, 0, 1 => 0xf00c6d0882d0e580003c89128220b43960000f328220b40b05580000c02018220040460000f00c060882d19d80003c03018223680460000f00c3001822145800364030183c0b40460000f018220b40419980003cd800c060b40860000f0182235c0405580003c03358060b404603c290784a0882d011c003002c00c060b404600003008060880424580003c032b02d020386
  | 6, 0, 2 => 0xf15406088ba01180033c030183c0102b60000f018df2cc0405580003c03018170b404600003018de010441d580003c03018220202b60000f374060b40437180003c060882d168156000030881c010381d580003c030c06d0880460000f00c061f0ba01180003c890c04a0880460000f138060882d16980003c03018db0b4046000030e806088041d580000c020181e088046
  | 6, 0, 3 => 0xf00c060b4bf1118001802c00c060b4086000060882d0e4151d580003c03018220b4e060000f00c302302201180000c30018360107560000f00c1b0180411180003c03018340104460000f00c300183701180033c030183c0b40860000e018220b4041d580003ca800c060882b60000f1ac060882d0118000b003018220b40a60000f00c060dc2d0e580f00c060042d244087
  | 6, 0, 4 => 0xf00c6a0182201180003c71018220b40460000f3a006088e702180003c030182235c0860000f00cca0880b0ad80000ce60882d010e560000f0b0030182d02180003c030882d010e460000f00c060880438d80003c03018220b4e260000f00c06088e10b580003c03018220b46e60000f00c110b4040218000c006088040547560000f00c061b02d01180003c6000c060b4476
  | 6, 0, 5 => 0xf038060881c01180003c030182d0284460000f248031b4220b580003c03018df2cc0860000f00c3023c2201180000c060882d1087560000f300030188501180003c03018220b4ec60000f00c063ac2d01180000c063a8220700460000f00c060047701180000c06088e90107560000f00c3a088040e180003c03018221682b60000f1d0060882d01180003c030c03c004046
  | 6, 0, 6 => 0xf24830018222458000b0060882d0101560000000c020180411140003c0301822010f260000f0c0220103805580f3c403018220b40470000f00cca088d702d80003c0301822010f060000f0882d0e4380558003bc03008060880460000f00c300d8040e180003c03018370b4ee60000f00c063b42d01180003c060881c0e41560000f038220b4040e180000c06088390ac756
  | 6, 0, 7 => 0xf00cf71b42201180003c030c0410880460000301822134041d580000c060882d010f660000f00c060881c10980003c55328060882d60000f00c410882d0e580003c03018220e4bb60000f00cca0187c0b58002c4030e81e0880460000f00c300182225180003c03018221004760000f00c063d4043d180003c030c0060883960000f00cf30b40420580000c3001822020756
  | 6, 0, 8 => 0xf00cff0882d01180003c030183c0b41360000f00c6d088ba01180003c03018220b4fe60000f00c220e42b0e180003c0301822070fd60000f018220b4913f180003c03018220e4fb60000f00c06088fa3e580003c1b080060880460000f00c060042d06980003c030882d1083860000f00c06088de0118003e0290182d0104460000f180060a82d01180003c030d4220d0046
  | 6, 0, 9 => 0x10800c22070040e180f00d07018220b40870000f018220110605580003c03414060880460000f00c060882d11d80003c03410220b40460000f0080e018220118000b003018220b40860000f00c060882d40d80003c030c0220203860000f00c060b50211180003c060882d0110160000f0182d0104405580003c4e0182d0104460002c00c06088040ad80003c92018220b5006
  | 6, 0, 10 => 0xf00c22134040e180003c55018220b4f960000306c1e0881c01180003c03434010b40460000f00c0607c1c01180003c030c0110880460000f00c060882d4318000000f038060d80450000f00c061f02d01180003c030187c0b4f960000f00c060880442d80003c03018220b50a60000f2240306c2201180003c03044220b43960000f00d090182201180003c0334c06010446
  | 6, 0, 11 => 0xf00c06088972ed80003c03018040ac4460000f0c0222000405580003c032786d0882d60000f00d140882d44d80036429018220b40460000f00c060b40844980003c03018220111160000f00c300d88001180003c030c0060889860011000c060882d43d80003c030c0060889760000f00c310882d01180003c030182d0110e60000f154060882d01180003c450183c0b4046
  | 6, 0, 12 => 0xf00c0608808419800300030182d010756000cf00c020182201180003c030c0062640460000f00c060b40811180000c060882d2fc756000d000c060f02d01180003c03018220b41a6000000b0060a82d01140000c7b0182207004603cc700c060881c021c0003c030e8220040460000306c06088041d580000c06088340107560000f00c020182210980003c03454010b4046
  | 6, 0, 13 => 0xf00cca1b4220b580003c30088010101560000f00c0635c0411180003c03468220b40460000f00c060891901180003c0329c06088046000b100c1e0884d0118000000f00c060502d50000f00c06088ba0e580003c030c0360040460000f038220042d01180000c06089180107560000f00c0645c2d0118003e0290d4220b40460000f00c060880445980003ca800c060b4446
  | 6, 0, 14 => 0x3008070182201180003cc0114060b40460000f47003018220b580003c033282d02c446000030c0020182201180000c02038060880460000f0d4220b40405580003c031ec010b40460000f154060882d1f580000c22378040e07560000f00c82018220b580003c033380608804600003008060882d0e580003c030187c0b47d60000f3a00639c0411180003c030182d0211b6
  | 6, 0, 15 => 0x1210a4060882d01180000c06088de4807560000300806088042ed80003c0310c110880460006000c060b4081d580003c03018222dc0b60000f00c060881c2fd80003c0306c220103860000f47c4a0882d01180047803008060880460000f00c220d0040e180047403078220b40460000f00c300888002180000caa008060880460000f00c060b45a11180000c060882d028756
  | 6, 1, 0 => 0xf00c060882d14580000c30018041107560000f49c060882d24580000c060b4941107560000f00c064982d02180003c03018220b5256000030182d0e4441d5800490060882d1f41560000f300030b4040e180000c450183c0b40460000f300030181c01180003c290d4220b40460000f48c030182d01180003c060f02d0201560000f00c220b4bf0e180003c03019220b4046
  | 6, 1, 1 => 0xf00c060302d0e580003c03018220700a60000f00c060b52b11180003c031b4220b40460000f2244a0882d01180003c031b4220b4f960000f00c300880102180003c03018224a84260000f00c35088040ad80003c030c09e0182260000003c030442d02140003c6000c410b404600045018220f02d01180003c034a4060880460000f0c00e018220e580003c03019280b4396
  | 6, 1, 2 => 0x12400c060887d0ad80003c060882d04c1560000f018220b4044b580003c06088b701015600003018360b4041d580003c6000c2d0203860000f00c060dc2d01180003c030183c0202b60000f180030181c02180f21003018220b40870000f00c300180c01180003c03018220b52c60000f00c060881c09580003c030d4220b40860000f00c220b40a0e180000c060042d020756
  | 6, 1, 3 => 0xf00c2d250440e180003c03018950880460000f280030c02201180003c030882d0113160000f00d300882d01180003c030181c2504460000f2b8060a82d01180003c030182d0112f60000f00c2d0e4440e180003c030192e00408600003324010b4041d580003c030181c0e4446000060882d010151d580000003008220103850004e018220b4041d580003c03018520b4516
  | 6, 1, 4 => 0xf80a4060881c01180003c033252e0040460000f0192e0880405580003c03018224d43960000f00cf30b4080e180000c020182239c046000030080637c2201180003c03018220b534600003018220b5334c980003c03088390e10660000f0f403018220b580003c030192e0d80460002c00c060b40411180000cd3018220107560000f00c06088400e580003c030c004110386
  | 6, 1, 5 => 0xf00d3a0882d02180003c03018224e40460000f00c060893801180000c06088040ac7560000f138060881c01180000c06089370107560000f00c360b4040e180003c03018360700460000f00c06088130ad80003c03018560b40460000f00c6d0882d1f580003c03104221000460000f00c010b4080e180003c03018220b5366000f80a4220b4040e180003c0301801070086
  | 6, 1, 6 => 0x14100c220b40450180003c03018220b53f60000f00c060882d0e580003c03018220b53e600003018220b4081d580003c92018220b491600003008060883c01180003d3d018220b40460000f00c060893c3e580003c030193b0b40860000f0882d0103805580003c03324010700460000f00c06088b702180003c4e0882d010386000030a4060f02d02180003c060881c010156
  | 6, 1, 7 => 0xf00c220b54551180003c030882d02d4360000f00c064b82202180003c0329c06088cb600006078220700405580003c45018220102b60000f00c1b0782201180003c03018041110660000f00c1b0880101180003c032d4060880460000f00c8f0b4045098002a003018220b47560000f00c300182201180003c600182d0107060000f00c060882d25180003c0334c22010386
  | 6, 1, 8 => 0x300080e018220118002c41e0882d0101560000f00c220102b0e18002c44e078220b40460000f00c061482d0e580003c03018220b54760000f018220b46205580000cca0882d02c756000cf114060f02d01180003c45018220b40860000f00d460183601180003ca703806088046000e80182239c041d580003c03104220b4046000030182235c041d580003c0301822010bb6
  | 6, 1, 9 => 0xcf00c3c0b4040e180003c030c08001044603c030784a0881c011c0003c030c0062980460000f00c065302d02180003c030882d0203860000f00c060880452d80052803018220b4046000cf00c060f01c01180f00c4a088010700470000f00c060881c02180000c0637cb30107560000f00c300185201180003c03019490b40460014800c060f02d01180000c060882d168756
  | 6, 1, 10 => 0xf018d50b40405580003c03018225500460000f54c060882d24580003c03044220b40460000f00c060f02d11d80000c0607822010fb60000f00c065482d2fd80003c02018220101560000f544060882d54180003ca800c220b43860000f00c060882d3b980053c060882d0114e60000f2a0030182207180003c03008060d80460000f120060882d02180003c035342d010386
  | 6, 1, 11 => 0xf00c430182201180003c030c0062b008600003018220b40416d80003c03018220705a60015500c300182201180003c030c001010446000b100c1e088040ad80000c30008060884260000f00c06088620ad80003c03328220700b60000f00c060882d26180003c03018220b49760000000c020880101140000c06078220700860000f3a02239c040e180003c03088d7010386
  | 6, 1, 12 => 0xf00cf70182201180f00d580184a0880470000f00d570182201180003c03078010b4086000030882d0e4381d580003c03018990b40460000301822070391d58005540301822010bb60012403c030180c0b580003c06088080ac1560000f00c350b40411180000c0201822010a96000b100c1e0882d02180003c0337cb30103860000f00c065582d01180003c030882d168386
  | 6, 1, 13 => 0xb100c1e0882d16980000003018220102650000f00c30004b301180000c02018220b40460000f180060a82d02980056803018220b47d60000f00c065642d02180003c060880438c1560000f1381e0882d01180003c060882d1b81560000f00c30018042c9800490030182d1f44460000f00c020182202180003ce80182239c6260000f29c06088e701180000c30088040e0756
  | 6, 1, 14 => 0x30a4020182201180050403018220700460000f00c060b41311180003c060895c0101560000f00c062dc0411180000c060881c0106860000f00c2256c040e180003c03018221dc0a60000f00c22070390e180000c02018220d804600003008061282201180003c030e8060883960000f018224a8f905580000c02018220101560000f18c060882d01180003c53018220b4046
  | 6, 1, 15 => 0xf00c9e018220b580000c06088044187560000f0c00e018220118002c4030882d0106860000f00c064a02d01180003c030c0060d83960000f038060882d0e58000b0030882d010386000030182d010441d580003c03018221b82b60000f00c060882d57980000c1e0881c0100b60002c00c060881c01180003c6000c061dc0860000300806088040e580003c0301822574046
  | 6, 2, 0 => 0xf00c060896301180003c03178220b40460000f018223780405580003c03018220b56260000f00c22011610e180003c450182d0104460000f00c060302d01180003c03019600882d60000f00c060dc4d01180003c0e01822010bb60000f00c064b80411180003d1e0380608804603c030080608804245c0003c030182257c0460000f00c060880838d80003c30018220e4156
  | 6, 2, 1 => 0xf00c1e0882d16980f3c403018220b40870000f00c0637cb31b980003c06088770101560000f00c060b4082fd80003cc7018220b49160000f00c300182210980003c03038060884260000f00c2d010440e180003cc00182a0b40460000f00c060700411180000c3a018220700460000f00c060882d59580000029018520b4045000030c022200041d580003c03018b3011646
  | 6, 2, 2 => 0x30181e0700411180003c03018220b56b60000f00c064b8b301180003c030882d0116a60000f00c270182201180003c03018220d05160000f00c060893501180003c0301822108bb60000f00c060896902180003c060882d11c15600003078220b4045a180f21003018220b49170009200c020182201180034003018220b56760000f128220b40459980003c03088040e1066
  | 6, 2, 3 => 0xf018220b41a05580003c030182211c2b6000030183c0b4081d580003c035b0060880460000f018040ac440558002c4030782d0104460000f00c060b46211180003c03018221343960000f00c06088de02180003c0328406088046000030d4220b4041d580003c600182a0b4086000030c022004041d580003c600182a0102b60000f0187c0b4040558004200301822070396
  | 6, 2, 4 => 0xf00c061f02d02180003c031043c0b40460000f29c060880405580003c03018220b56f60000f15406088040ad80003c030882d5b83860000f00c300182200180003c03018222dc9160000f00c225b40441980033c030183c0b44760000f00c061f0040ad80003c0300806010446000030e8020182201180003c03324010b41a60000f0182d0204405580003c03018221dc086
  | 6, 2, 5 => 0xf00c060f01c02180000c06088de0e47560000f2a055018220b580003c030882d01172600030008060880405580003c03018a60b40460000f00c060882d21980003c030882d0117160000f00c06088e710980003c20018220700460000f00c061482d01180003c55018220b40860000f018220b4045c180000c30008060d80460000f00c350881c0118000080e018220b4046
  | 6, 2, 6 => 0xd000c060f02d02180003c0306c060883960000f00c300042d02180003c03018220d03960012400c220b47d0e180003c030e89e0182260012400c060881c1f580003c0301822011746000f80a4060882d14580003c030f02d0203860000f5cc060882d01180000c060882d04c7560000f00c060202b11180003c03018220682b600003018222dc041d580003c030182d010836
  | 6, 2, 7 => 0x15500c060882d01180000c064b8220107560000f5f0220b4045ed80003c030182d1b84460000f00c060882d5e980003c060882d144156000035e406088041d580003c03018520b486600003008060882d10980003cc000c060b43960000f00c30018222fd80003c0308978010386000030183c0b4045dd80049003008060880460000f00c060b4045d980049003018220b5756
  | 6, 2, 8 => 0xf00c220b4130e180003c4e018370b40460000f00c064a8f911180003c03088b70103860000f00c060881c04d80000c30008060880860017f00c060882d01180003c29018220b45160000f00c060882d5f9800114060882d0107560000f1b4220b40405580003c030197d0b40460000f00ca70182202180003c03018ac0b40860000f300030c00601180003c030180438c446
  | 6, 2, 9 => 0xf0c00e0182210980003c030182d010b260000f00c060882d60980000c02018220104460012421003018220b580003c030c0060880a603c03128010b404021c0003c03018220b5816000030882d010381d580003c030c08f0104460000f00cd3088042ed80000c0232806088046000600b0060a82d01180003c03600220b40460000301822070041d580003c060dc2d010156
  | 6, 2, 10 => 0xf114060881c01180003c03018220b58560000f00c300183911180003c03610220b40460000f00c6d088040ad80003c89128220102b60000f00d2e088040e180003c03018220b5836000e800c020182201180000c060882d4807560002c00c060887701180003c030c006010c360000000c02018220e540003c6000c300180860000f00c06088510ad80003c2c0182a0b4046
  | 6, 2, 11 => 0x6088040ac151d580003c03018de0104460000f00c22070040e180003c03018220b5896000f80a4060882d0e580000c060882d1887560000f00c3a0182201180000c060881c010e560000f00c060dc040ad80003c03018220b58860000f00c060882d61d80003c031b4220b40860000f2244a0882d02180003c450882d0103860000f00c300189411180003c03618220b4046
  | 6, 2, 12 => 0xf00c060882d63980003c0e018220b4046000060882d020151d580003c03018220b58d60000f00c06078140b580003c03018360b43960000f00c060882d32d80000c02018222cc0460000f00c060882d63180003d8b018220b40460000300806088043e580003c030c0060040860000f00c066282d02180003c03018370b4086000f80a4300182201180003c0608939010156
  | 6, 2, 13 => 0xf00cc90c00101180f07403018220b40470000f180030442d02180003c30018220101560000f018220b49405580003c4e0c0060880460000308c060881c01180000c02018220107560000f00cc90042d0e580003c03018770104460000f00c060b40463d80003c060882d0e41560000f00c110882d02980003c030c0060d80460000f00c0e0183601180003c4e018220b4396
  | 6, 2, 14 => 0xf00c06088e901180003c03018370b45a60000f00c220b4620e18002c403078220700460000f00c060881c18980003c06089920119160000f00d900882d01180000c1b008060880460000f104220b40405580003c06088042ec1560000f00c06089360ad80003c0e018220d80460000f00cd3018220e580003c030182d11c4460000f00c060d8042ed80000c1e0881c010386
  | 6, 2, 15 => 0x2c018220a82d01180003c030c0cc0880460000f0882d0203805580003c03018220e42b60000f018220700805580f31c03018010b40870000f654060882d01180000c06088080ac7560000f24806088910ad80003c03018220b44260000f00c060882d65180003c0364c060882d60000f088040ac3805580003c06088043ec1560000f154060b4041118000b0030182a0b4046
  | 6, 3, 0 => 0xcf00c300183c01180000c790c0060880460004b00c060881c01180003c03668410880460000f00c300182202180003d99018220b40460000f00c060b41a11180033c030183c0b43960002c00c060b40402180003c030182d0219860000f00c02088040e180003c0365c2d0104460000300806088041f580003c03018222502b60000f00c060882d3f580003c0365806088046
  | 6, 3, 1 => 0xf00c06088d70e580003c0329c060104460000f0182a0b40444980033c031043c0b40460000f00c410882d02180003c0301822020bb60000f2344a0882d01180003ca800c3001822603c8d00c060881c011c0000c060880438c7560000f00c060899d67180003c110882d01015600003018220b46e1d580003c03104220102b60000f00c06088140b580000d9b00806088046
  | 6, 3, 2 => 0xf00c060b40468980003c030c0ca0880b60000f684060882d01180000c300080601044603c030184a0f02d021c0003c03088080ac3860000f00c060d8e701180000c060892a3e47560000306c1e0882d01180003c03018df0d80460000f00c06088083ed80003c030042d011a060000f00c0607c2d01180003c03018220119f60000f00c066782201180003ce80182239c396
  | 6, 3, 3 => 0xf00c110882d02180003c030880438c386000030181e0884d01180003c030882d1b83860000f00c060882d00180003c03018220706e60000f00c11088040ad80000c02018220102660000f00c220b4e00e180003c03018090b40860000f00c060b40468d80003c030c0060885a60000f300031782d01180003c03414350880460000f00c0637cb30e580003c030182d04cbf6
  | 6, 3, 4 => 0xf2244a0b40411180003c030180c0b40b60000f00c224a8f90e180003c03018220b5a760012400c061f02d1f5800008060882d0101560000f0c006088040bd80003c03018010b40a60000f00c060b45111180000c060882d011a66001a500c060882d01180000c02018360b40460000f00c060895402180003da400c060882d6000030c006088391d580003c06088ba010156
  | 6, 3, 5 => 0x1ae00c060882d01180003c03018226b40460000f00c1b0182201180f00c060042d020c670000f0cc30018220118000a4060882d011ac60000f00cca0882d6ad80003c036a8220b40460000301822378041d580049055018220b47d60000f00c060882d6a5800180060a82d01075600003078220041c01180042003008060880460000f00c066a02d01180003c031b42d010446
  | 6, 3, 6 => 0x3c0308c060882d021c0003c03018224600460000f2a0030182215180000c02018220102b60000f00c06088ba02180003c030c0060883b60000f278060882d0558000b003018220b439600003018220b4471d580003c030c0220e43860000f300030182d01180003c03128010b40860000f0c00e018360118000182d0104405475600003018221dc041d580003c03018220b4bf6
  | 6, 3, 7 => 0xf00c9b0182201180000c65008060880460000f00c22378040e180003c600a82d01038600055018220b4041d580003c03018520d00460000f00c06089af01180003c060302d0101560000f180060a81c01180000c1b0181e08804600003008060882d02180003c030c001010086000030187c0b4041d580003c03008220040460000f00d58018220118000b0030c006088046
  | 6, 3, 8 => 0xf0b4041103805580003c03088770103860000f00c06088de48180000c065642d011b260000f180030182d02180003c060700411015600003018040ac441d580003c030192e0890c60000f00c300183610980003c03018220b5b160000f00c060882d09580003c0e018220b44260000f114060882d11d80003c03018220b40a60000f00c060882d6c180000c0201822010426
  | 6, 3, 9 => 0xf088040e10605580003c030182d0e44460000f00c220b4470e180003c0608840010156000030182d020441d580003c032d0060880460000f00c060881c11d80000003008060880450000f00c9e018220ad80000c060882d0687560000f248060b49111180003ca0128220b40460000f00c06088046cd80003c030d4220b45160000f00c060b40430d80003c3001822108156
  | 6, 3, 10 => 0x2c00c110882d01180f12c03018220b40870000f154060881c01180003c03089b60103860000f00c7c0b4040e180003c030180c0102b60000f00c060882d17580003c03018220e50660000f224220b4046d580003c03018ac0b41360000f00c061f01c01180003c030c00601044600c290181e0881c011c0003c03018220b5b460000f0c00e0182202180003c030182d250446
  | 6, 3, 11 => 0x3cc700c060882d44dc0003dba0882d011b960012400c6d0882d1f580003c031f8060880460000f00c060042d0218000a4060f02a0b4046000f80a4060882d01180003c03018220b5b860000f00c060302d02180003c03018220102660000f00c410b40411180003c0301804110bb60000f154220b4040e180000c06088de011b760000f00c063cc2d02180000ca701822010756
  | 6, 3, 12 => 0xf00c2d020440e180003c060882d0101560000f00c220b41a0e180003c036f4220b40b60000f00c30088800e580003c03450010b40460000f138060882d01180003c030181c0204460000f00c060881c0698006f0060882d011bb60000f2a0060882d24580f00c020184a0880470000f00c060d82d01180003c030102b1103860000f3a00e0182201180003c03018043ec446
  | 6, 3, 13 => 0x3018220b4511d58000002c00c060b408500003018220b47d70980003c03704010b4046000f80a4061482d01180003c033280c0b40b60000f00c300183600180003dc0128220b40460000f00c220203841980003c03018220b5bf6000cf00c060f04001180003c030882d0109d60000f00c060884002180003c060882d011be60000f00cc90042d01180003c03018220b5026
  | 6, 3, 14 => 0xf00d9a0182201180000cc9008060880460000f00dc60882d71580003c0301822084046000030c002088040e180003c030c0220043960000f018520b40405580003c0306cca088046000031b4220b4041d580003c03710220b404600089128220b4041d580003c0e018222cc0460000f00c060882d70d80003c0e01822010f960000f00ca7088040e180003c030442d010446
  | 6, 3, 15 => 0xf00c300182213d80003c0672c2d0119860000f00c065342d01180033c030183c0b4046000031e4060882d01180003c03018220b40860000f00c060882d72980003c03278220b40b60000f0a4061482d01180003c030c0350880460000f00c067240411180003c03018220b5c8600003018370b4041d580003c03019c70b40460000f00c350882d0e580003c03018224dc046
  | 6, 4, 0 => 0xf00c6d0881c01180003c03018520102b60000f2244a0881c01180003c03018ba0104460012400c30018221f580033c030182d010b860000f00c06089cd01180003c030882d1443860000f00c300183c02180003ca800c060882d60000f00c301402201180003c03018220705160014800c1e0882d01180003c060b4045d81560000f00c060882d73180003c0301822071256
  | 6, 4, 1 => 0xf24806088b724580003c03018220b5d06000060881c010151d58000b003018010b40460000f00c0673c2201180003c03018220b45a60000f00c370b4040e180003dce018220b40460000f00c060dc1c01180003c030182d0214260000f00cca0882d02d80003c03018520b408600003008060b40411180003c030182235c0460000f018ac0b40805580003c030182235cf96
  | 6, 4, 2 => 0xf00c300185701180003c03019d30b408600003018220b4941d580003c030182d0201060000f00c060b55e11180003c030182d251d26000000080e0182201140003c030c00608813600003018220b4391d580003c030195d01044600092018220b4911d580003cdd00c060b40860000f00c060880474580000c02018220100b60000f00c06088b70e58000882d01038054756
  | 6, 4, 3 => 0xf00c060882d4ad80003c030192e08839600003104220b4041d580000c06088042ec7560000f00c0615c042ed80000c29018520b4046000030c0020888001180003c03278060b44460000f2b8030182d02180003c30038060104460000f018220b4040bd80003c03018ac0202b60000f00c067542d01180003c030882d4d0386000030c006088041d580003c03750010b4046
  | 6, 4, 4 => 0x3088040ac381d580003c03018220b5da60000f00c06089d901180003c3a018220101560000301822010fb1d580003dd8018220b40460000f114060882d0e58000000f00c300040850000f00c1b0181f01180003c030182d75c4460000f00c220b40475980003c060882d620156000b100c1e0dc2d01180003c033242d0101060000f00d9b01822109800000450183c0b4045
  | 6, 4, 5 => 0xf00c060881c0e580003c03018220b5dc6000030882d020381d580003c920882d2443860000000c020182210940003c0e018360b40460000301822070081d580003c030c0090880460000f248060881c24580003c030182276c0860000f114300182201180003c600182a1dc0460000f0881c0103805580003c0329c220040460000f0cc060882d0118000a406088520b4046
  | 6, 4, 6 => 0xf00c410881c01180003c060882d011de600003044220b4041d580003c03010440e10660000f00c06100041118000b003018220b40460000f00c30088040e180003c030c0061084460000f00c220b4940e180003c30018360101560000f00c060882d0ed80003c03019dd0b40860000f114410882d01180000c30008220040460000f00c060881c25180003c030882d0e4386
  | 6, 4, 7 => 0xf00c3a0182202180003c03018360b44260000f00d150182d02180003c03088043ec3860000f00c06089e278580003c030c0060886160000322830018220118002b829018220b4046000030181e0881c0e580003c6000c3000404600003008060882a01180049003018222e87d600003008062b02201180003c03088040e0bb60000f00c067802d02180003c0377c060882d6
  | 6, 4, 8 => 0xf0182d0201566180003c550187c0b40460000f038060882d0218002c4030c01e08804600003008060880402180003c030c0060886260000f018220e42b05580003c03019e50882d6000b100c1e0882d0e580047429018220b40460000f03806088040ad80f00c23018220b49170000f018220b44205580003c030881c0203860000f00c067902d01180003c03018220b5e36
  | 6, 4, 9 => 0xf00c06089e701180003de6018220b40460008b00c300182201180000c065642d02075600108018220700405580000c06088ba0107560000f038060880410980003c03008060883960000f0c0060880805580003c0308c220b40b60000f00c1e0dc2d0118002940300806088046000030c0060880409980003c03044220700460000f00c300183602180003c030182d010446
  | 6, 4, 10 => 0xf00c060b4047a980003c0308880010bb6000c000c060f02d01180003c030180c0b49160000f00c060d82d00180003c03018224d8e360000f00c1b0182209580003d95018220b40860000f00c300182219d80003c6000c060b41360000f00c067a42d02180003c30018220106660000f018221340405580003c4e018221340460000f00c06088420ad80003c03018220b5e86
  | 6, 4, 11 => 0xf00c060882d5b980003c037b0220b40460000f00c060883938d80003c030c0061b004600003008220b4040e180003c03018220b5eb6000cf0b0030182d011800420030182207008600003008060881c01180f31c06128220b408700003278060882d1d58000c00e018220107560000f00c06088d710980003c6b0c0060880460000f00c222e8040e18004900f00c06088b76
  | 6, 4, 12 => 0xf080060882d01180001822378040547560000f00cb90882d01180022403008060880460000f1c4300182201180003c030d4220b40460000f00c060884d0218003e029018220d0046000030180c0b4041d580003cc000c060b45d60000f00c06088e718980003c03018010b41360000f00c060882d7b580003c030c0220040460000f180450182d01180003c030c0060886e6
  | 6, 4, 13 => 0xf00c06088047b980003c7401822010bb60000f00c6d1f02d01180000c30018221087560000f00c060f02d02180000c2d010440e07560000f06c060880405580003c0608834010156000030181c010441d5800504030881c010386000f8018220b40427180003c03018220b44f6000f8300290182d01180000c06089630107560000f1d0300182201180003c0308801010bb6
  | 6, 4, 14 => 0x3018220b56b1d580003c4b128220b40460000f00c351482d0118000000306c1e0880450000f00c060b4082e180003c0301822674f9600003518020182201180003cc00182d0101560000f00c9e0882d0e180000c22010384187560000f0c00e088040e180003c551b4220b40460000f00c9e0182207180000c06088400107560012400c060882d1f580003c060882d2fc156
  | 6, 4, 15 => 0x301822378081d580048403018220b47d60000f00c067cc2201180003c06088e7011f260015a00c1e0882d01180003c45018221000460000f234030182d02180000c9e0181e0881c60000f00c060442d0218004900308c060882d60000f00c067c42d02180003c030302d0103860000f00df00882d01180003c03088040e1ef60000f00c060884d16980003c030180c070046
  | 6, 5, 0 => 0xc020183601140003c600182d0201560000f00c30088420e180003c600c0060a80460000f00c060882d04d80f0a40612822070047000030784a0881c01180000c3001822010f660000f00c06088bf0ad80003c03070041103860000f00c06088de0e580003c034e8220b40460000f018220b40a05580003c600182a0b43960000f018220b5b005580003c030e806010446
  | 6, 5, 1 => 0xf0182d2504405580003cc000c060b40860000300806088040e180003c060b4391101560000f00c06088770e58002f403018220b40460000f038060b40411180000002018220101550000f00c22100040e18002c4032781e0882d60000f30003018040ad80000c060882d0107560000f224a71282201180003c0306c060880860000f00c0615c2d01180003c03018220d0086
  | 6, 5, 2 => 0x3c030184a0881c021c0003c030187c0b43960000f114060882d01180003c030182d011f66000b100c020182201180003c03278060502d60000f00c067d42d02180003c030c00608847600003008060881801180003cc02a0030182d60000f00c064b82201180003c035e4060880460000f00c060b4047d180003c03018c10b40460000f0c0060104405580003c060882d010b66
  | 6, 5, 3 => 0xf00c067e82d01180003c030182d1084460000f018360b4040558000b003018221d804600003008220042d01180003c550c0060880460000f00df90182201180003c03330220b40b60000f18003018080ad80003c03104220b44760000f154060882d0e580003c030c0061f00460000f018010b40805580000c061482d0107560000f018220b5f87dd80003c03018220282b6
  | 6, 5, 4 => 0xc020182202140003c037f0220b40460000f31c060882d31980003c03018940ac4460000f324010b40405580003c030c0220101060000f00c300880420580003c03018390ac4460000f180110a82d01180003c48018220b40460000f00c060882d7ed80003c030c0ea08804600003018223781c01180003c030882d0103860000f0c00e0888001180003c030c0221fc046
  | 6, 5, 5 => 0x10800c060700411180000c062b02d020756000f800c02018220118000000f03806088425000f80a406088040ad80000c06078220700460000f00d140882d02d80003c03044221dc0460000f00c060882d18580000c8a018220b40460000f00c300180811180003c030c0060881a60000f34c060880405580003c03018220b520600003008060892a01180003c03018220b5fd6
  | 6, 5, 6 => 0xb100c1e0882d01180003c030184d0104460000f00c068042d02180000c060881c0120060000f00c060882d18980003c030c0222004260000f00c060d8040ad80003c84018220b49160000f00c060882d7fd8003e029018220b40860000f00c06088f97f980003c30038220040460000f00ca7018220e580003c031482d0103860000f00c06004080ad80003c0301852070046
  | 6, 5, 7 => 0x3008060888001180003c03018220b606600003018220b40409980003c92154060882d60006000c020182201180003c03018360b40860000f00cc9004040ad8003e0a80a4060882d6000030c002018220e580003c0301a050880460000f018220102b05580003c9200c061f02d60000f00e040182201180003c030182d0220360020200c060b40446d80003c4e018220102b6
  | 6, 5, 8 => 0xf018220b40805580003c030882d0120860000f00c0608a070e580003c03450010b40860000f138060882d02180003c060882d728156
  | 7, 0, 0 => 0xf00dc6018220b40470000f00c06088040ace370000f23403018220b40470000f00cc90882d0103870000f00c06044220b40470000f00cc901822070047000b103c03018220b40870000f00c067c4220b40470000f00c060882d012097000f803c060882d0101570000f00c060882d011c27000b103c03018220102b70000f00c060882d010b870000003c03008060880460000f018224a82d0101570000f00c060882d020387
  | 7, 0, 1 => 0xf018220b4042441570000003c03018220b46e6000b103c03018220b45a70012403c03018220b43970020a03c03018220b40470000f00c060892a0b4087000f803c03018220102b70000f00c060882d0105170000f30003018220b40470000f00c060892a0102b700003018220b40402c7570000f018220b4800101570000003c03018220202b60000f180060882d010157000f803c29018220b40470000f0c00e018220b4047
  | 7, 0, 2 => 0xf00c060882d0114e70000f00c060881c0100b70000f224030182d0104470000003c03018224a8f960000f18003018220102b70000f0a4060882d0109170000f00c220b4040e10670000f0181e0882d0101570000f018220042d0101570000f00c30018220b44270000f00c060882d011327000f803c03018220b40870000f00c060b41c0104470000003c0301822010e360000f00c067d4220b40470012403c030c006088047
  | 7, 0, 3 => 0x3018ac0882d0107570000f00c060882d0120c70000f00c060882d2440870000f3a003018220b4397000f800c29018220b40470000f00c30018220104470000f00c060882d250447000cf03c030183c0b40470000f00c06088042442b70000f00c060882d0e44470000f00c30328060880470000f00c0682c220b40470000f00cca018220b43970000f00c060882d2000870000f18003018220b40870000f00c220b40402c387
  | 7, 0, 4 => 0xf00c060882d0120370000f00c06804220b40470000f00c06078220b40870020e03c03018220b40470000f00c060882d0101570000f00c4e018220b40470000f00c06088010b40870000f49c03018220b40470012403c9200c060882d70000f00c06078220102b70000f3a0030c00608804700003018220a82d0107570000f5f0060882d0101570000f00c06088010102b70000f00c06834220b40470000003c030c006088396
  | 7, 0, 5 => 0xf00c060882d2500470000f00c060882d0120f70000f00c060882d2cc3970000f00cc9088010b40470000f00c060882d0116870000f00c060882d0103970000f00c29018220b40470000f00c060882d3e439700003018220b4040207570000f248060882d0109170000f00c060882d011bb70000f00c060882d0201370000f00c06088360b40470000003c03018223780460000f00c06128220b40470000003c600182a0b4046
  | 7, 0, 6 => 0x12403c03018222e80470000f00c06088040e10670000f36003018220b40470000f00c30018220107570000f00c220a82d0103870000003c03018220b44760000f00cac0882d0103870000f00c060b4041103870000f00c060882a0700470000f00c060882d0e47570000f28003018220b40470000f00c062b0220700470000003c060b4041101560000003c03018221dc0460000f00c30018222cc0470000f00c3001822010f97
  | 7, 0, 7 => 0xf00c060882d0106870000003c03018220b41a60000f3a0030182239c0470000f00c060882d1f4397000600b003018220b40470000f84403018220b4047000cf00c060883c0b40470000003c03018040ac44603c03018220042d0109180000f00c060882d0121070000f00c220b4040203870000f00c060881c0100870000003c55018220b4046000b103c030182d0104470000003c030187c0b40460000f018226482d010157
  | 7, 0, 8 => 0x8900c060882d0107570000003c0329c06088046000f803c030182d0104470021303c03018220b40470000f00d9b0c0060880470000f00dc0018220b40470000f848030182207004700003018220b41c0107570000f00c1e0882d0100b70000f0b003018220b40470000f00c064a82d0104470014103c03018220b40470000f24803018220b40470000f00c220b4040e14070000f00c30018220107d70000003c030182d020446
  | 7, 0, 9 => 0xf54c03018220b40470000f00cca0180c0b40470000f00c060b4042444470000003c03018220b45160000f00c220b41c0103870000f00c0608a150b40470000f00dbd018220b40470000f00c3a018220b4047000cf03c060882d0101570012403c03328060882d70000f00c060b4800104470000f180030182d0104470000f00c060882d0e50f70000000c30008060880460000f00c0637c222cc0470000f00c060882d012147
  | 7, 0, 10 => 0xcf03c03018220102b70000f00c060882d0117b70000003c03018370b404603c030a4060882d0100b80010803c030c0060880470000f00cc9018220b41a70010803c03018220b43970000f00c060782d0104470000f0c0060882d0101570000f00c060042d010447000d903c03018220b40470000003c031b4220b40460000003c89128220b40460000f224030882d0103870000f00c30018360b40470000f2240301822070047
  | 7, 0, 11 => 0xf00c060882d0111270000f00c060042d2cc047000b100c060882d0107570000f00c30018220102b70000f86003018220b40470000f00c060882d0e42b70000f00e17018220b404700003018220b4040e07570012403c03018220b40470000f00c9e018220b4047000cf03c03018220b40870000f00c06858220b40470012403c03018220b4f97000f803c030d4220b40470000f00c060882d011f7700000018220b404054756
  | 7, 0, 12 => 0xc060882d0207560000003c92018220b49160000f00c060881c0103870000f00c060882d0104470000003c220b4040e01560011003c03018220b43970000003c060881c0101560000f00c30018220104270000f00ce6018220b40470000f00c060882d0219c70000000c06088040ac7560000f00cca018220b40470000f00c0608a1a0b40470012103c03018220b40470021903c03018220b40470000f00c30018220b4087
  | 7, 0, 13 => 0x3c03104220b40460000003c0301822010bb60000f54403018220b43970000f0184a0882d39c0470000f00c060882d0111b7000f800c060882d010757000b103c030882d0103870000f018220b4e7010157000b103c03018220700470000f018df0882d0101570000003c030c0060880460012403c03018220b47d70000003c03018220b49460000f3a003018220b404700003018224a82d0107570000003c03018220b4396
  | 7, 0, 14 => 0xf00c06088f50b40470000f00c0637c220102b70000f00c060882d0107570000f00c224a82d0103870000f00c060892a0700470000f374030182d0104470000003c030882d0203860000f018220f02d01015700003018220b4800107570000003c03018220700860006000c060882d010757001bc00c060882d0107570000003c03088040ac3860000003c0301822010fb60000f00c060b40411142703c030184a0882d010088
  | 7, 0, 15 => 0xf18003018220700470021b03c03018220b4047000030181e0882d0107570000f00c0672c220b404700003018220042d0107570000f00c1b018220b40470000f00c060882d39c0870000003c03044220b404600003018220b4042447570000f00c0637c220b4087000f803c030882d010387000f803c03018220700470000f00c225b42d0103870000f31c03018220b404700003018223782d0107570000f00c06498220b4047
  | 7, 1, 0 => 0xf00c060881c0109170000f00c06548220b43970000f00c0608a1e0b40470000f00c060882d0e4bf70000f00c064b8220040470000f00c060882d0107d70000f00c060883c0b40870000f00c060882d010e570000f00cc90c0060880470000f00c220b4800103870000f00c06874220b404700003018220b5330107570000f00c06870220b40470000f180030882d0103870000f00cc9018220b43970000f00c060883c0102b7
  | 7, 1, 1 => 0xf00e20018220b40470000f00c220042d0103870000f00c06078220700470000f87c03018220b40470000f00c06088010700470000f00c23018220b40470020203c030182d0104470000003c03018222e80460000f00c062b02d0100870000f00cf30882d0103870000f00c060882d0109c70000f00c220b4042443870000f00d9b018220b4047000cf03c030182d010447000d003c03018220b40470000f300030a4060b4047
  | 7, 1, 2 => 0xf88803018220b40470000f00c45018220b40470000f00c30018220100b70000000c060b4041107560000f00c060882d011b970000f00c060882d02c3970000f00c060882d011d27000b103c03078220b40470000f00c060893b0b40470000f018220b4040554e70000f00c060882d0110f7000030a4060883c0b40470000f00c300182d0104470000f00c0608a210b40470000000c02018220b40460000f00c1e0882d010387
  | 7, 1, 3 => 0xf00c8f0182d0104470022703c03018220b40470000f00c060894c0b40470000f0184a0882d0101570000f00e26018220b40470010803c03018220b40470000003c030180c0b40460000f12c03018220b40470000f00e25018220b40470000f00e24018220b40470000f00c060882d010c670000f00c060882d0e55070000003c03278060882d60000003c30038060880460000f00c060882d0122370000f00c060882d011a07
  | 7, 1, 4 => 0xf00c060882d010dc70000f00c060b4e70104470000f00c0637c2d0104470000f24803018220b40b70000003c03088040e10660000f00c060882d011ab70000003c03018221000460000f00c068a4220b40470000f0a406128220b40470000003c030c0060884260000003c030b4041103860022803c03018220b40470014f03c03018220b40470000003c030181c0104460000f018220b4040e41570000f0a4060882d010157
  | 7, 1, 5 => 0xf00c060882d0114470000f00c06088040ae0f70011003c03018220b40470000f00c06128220b40870000f00c06088040e42b70000f00c29018220102b70000f00c060882d0104270000f00c060882d011b270000f00c060882d0201570000f00c220b5450103870000f00c30018220a80470000f00c06128220102b70000f00c30018ac0880470000f00c060882a0b43970000f00c062b0220b43970000f00c06088040ac157
  | 7, 1, 6 => 0xf00cc9018010b40470000f00c06564220b40470022b03c03018220b40470000f248060882d0101570000f2a0030a4060882d7000cf00c060882d0107570000f00c30018220100870000f00c068a8220b40470000003c03018220b40460000f00c060882d7e00470000f00c060f02d0104470000f00c220b4040e08170000f00c060882d0203970000f00c29018220b40870000f00c1e088010b40470000f00c06088d70b4047
  | 7, 1, 7 => 0xf24803018220b40870000f018220b404055917000cf03c030882d010387000cf03c03018220700470000f24803018220102b70000f00ccc018220b40470000f18003018221dc0470014803c03018220b4047000cf03c45018220b4047000030c0060882d0107570000f00c0608a2c0b40470000003c03018520b40460000f00c06088040ae1070000f00c060882d011f270000f54403018220b40470000f6e8030882d010387
  | 7, 1, 8 => 0xf00c060882d010bf70000000c060881c0107560000f00cca018220b40b70000f018220b4040557b70000f224030c0060880470000f00dc1018220b40470000f22403018220b43970000f00c0608a2d0b40470000f00cc9018220b40470000f00c300882d0103870000f00d14018220b404703c030a406078220b40480000f00c06088040ae1470000f00c30018220700470000003c03018ac0b40860000f00c060882d070397
  | 7, 1, 9 => 0x3c030e806088046000f803c03018220b45170000f00c060b4041101570000f00c060882d0100a70022e03c03018220b40470000f180060882a0b40470000f00c06089e20b43970000f00d460c00608804700003018220b4e70107570000f180030182a0b4047000b103c03018370b404700003018df0882d0107570012403c060882d0101570000f018220b404055f770000f00c06548220b40470000000c220b4040e0756
  | 7, 1, 10 => 0x3c060882d0e41560000f00c060b4940104470000003c030c0060d80460000003c0e018220b40460000f00c060b4040e44470000f00c290182d0104470000f018220b4041101570012403c03018220102b700003018220f02d0107570000f00c060882d0100b70000f00c060882d02cf970000f328060882d0101570000f00c061282d0104470000f00c30008060880470000003c030881c0103860000f180030182d010087
  | 7, 1, 11 => 0xf00cca018220102b7000b103c03018220b43970000f00c060042d0100870000f8bc03018220b40470000f00c060887c0b40470000f00c30018220103870000f00c060882d0e43870000003c30018220101560000f00c220b4e70103870000f00c060882d0115070000f00cdf0882d0103870000f00c55018220b40470000f3a0060882d0101570000f00c060882d0e5c570000f00c0637c220700470012403c03018220b4087
  | 7, 1, 12 => 0xf3a003018220b40870000f018220b4040547570000f3a003018220102b70000f00c060882d0204470000f00c060882d1f40b70000f00c30088010b40470000003c03018220e42b60000f018220b4b30101570000f018220b4043e41570000f00cca018220b40870000003c03018220b44260000f00c220f02d0103870000f00dd4018220b40470000f00c06088040ac4470000f00c060883c070047000b103c030c006088047
  | 7, 1, 13 => 0xf00c060882d020f970000f00c060899d0b40470000003c03018221340460000f019cb0882d010157000f803c030c0060880470000f00c060882d011b570000f00e30018220b4047000f803c03018220b439700003018220b4041d53270000042003018220700460000f00c30018224a80470000f00c060882a0b40470000f00c062b0220b40470000f00c060892a0b43970000003c030c0060880860000f248030182d010447
  | 7, 1, 14 => 0xf00c060882d0114070000f31c03018220b40870000f22403128220b40470000f00c30018222000470000f00c060882d0207570000f2a003018220b40470000f180030c0060880470000f00c060882d2003970023303c03018220b40470000f00c068c8220b40470000f18003018220b43970000f018220b4041f41570000f00c068c4220b40470000f00c06088040ac7570000f00c060882d2cc0870000f00c060882d010087
  | 7, 1, 15 => 0xf00c06628220b4047000030184a0882d0107570000f00c06088370b40470000f00c06088041f42b70000f00c06078220b43970000f00c06088010b43970000f00c060882d0105a700003018220b4040547570000f00c0637c220b46e70000f00c0608a340b40470000f00c30018220109170000f00cca0882d0100b70000f84803018220b40470000f00c060882d244397000cf03c03018220b44770000f00c060882d011647
  | 7, 2, 0 => 0xd003c03018220b40870000f18003044220b40470000003c03018220b4bf60000003c0306c060880460000003c03018220d00460000f47c03018220b404700003018220b4040e47570000f00c060d4220b4047000030a4060882d0107570000f00c060882d1f408700003018220b4041d5bb70000f00c064b8220b40470000f00c300181e0880470000f00c0608a350b40470000f00c30018220040470000000c06088de010756
  | 7, 2, 1 => 0xf00c060881c0103970000f00c29018220700470000f00c4a0882d0103870000f22403018220b40470000f00c060882d0123670000f24803018220b49170010803c060882d0101570000f00c06128220700470000f00c220b4040e01570000f00c060881c0101570015a03c03018220b40470000f00c060882d0117770000f00c060882d0110070000003cc000c060b40460012403c030182d0104470000f00c06140220b4047
  | 7, 2, 2 => 0x3c030182d0e44460009200c060882d010757000ef03c030c0060880470000f00d46018220b40470000000003008060880450000f00c06088040ae2370000f00c060882d011fe70000f24803018222dc0470014f03c060882d0101570000003c6000c060b40860000f00c060882d0119870000f00cca0182d0104470000f00c220b4040e43870000f00c290882d0103870000003c03018220b40a6000030181e0882d070047
  | 7, 2, 3 => 0x23703c03018220b40470000f00c060882d011ac70000003c03018010b4086000003e029018220b404603c030184a0883c0b40480010803c03018220b40870000f00c02018220b40470000f00c060b4041111b70010803c03018220102b70000f00c060882d0111370000f00c06089e20b40470000f00c060882d020c670000003c030c0060104460000003c030182d2504460000f3a0030182d0104470000f018220b4040ac157
  | 7, 2, 4 => 0xf00c063d42d0104470000f00c060b4041107570000f00c060882d0103870014103c030882d0103870000f00c060882d011c570000003c03324010b40460000f248030882d0103870000003c060882d0101560000f018220b5f80101570000f24803018220700470000f00c060882d0116770000003c4e018220b40460000f00c060b4b30104470000f00c060b4043e44470000f00c06024220b40470000003c03018360b4046
  | 7, 2, 5 => 0xf00c4a088010b40470000003c03018220b40860000f00c060b4041f4447000b100c06078220b40470000f8e803018220b40470000f00c9e0181e0882d70000f00c060882d0107070023903c03018220b40470000003c03018220102b60000f00c060882d010e370000f00c060b404110f470000f00c0608a380b40470000f18003018010b4047000b103c03018220b40470000003c0334c060880460000f00c060882d0202b7
  | 7, 2, 6 => 0xf324060882d0101570000f00c060882d011437000cf03c03104220b40470000003ce80182239c0460000003c030182235c0460000f00c060f02a0b4047000f803c03018220b4047000cf03c030c0060880470000f00c060896d0b40470000f00cca018220b49170000003ca800c060882d6000cf03c03018220b43970000f00c060892a0b40470012400c060882d0107570000f00c1e128220b40470000033c030183c0b4046
  | 7, 2, 7 => 0x3018220b404110757000f803c03018520b40470012403c03018220700470012400c060882d0107d70000f00c060b404111d270000f00c060882d0123b700003398060882d0107570000f00c30038060880470000f00c060f02d0100870000003c03018df2cc0460000f18003018220b404700003328060882d0107570000003c03018220b45a60000f6f003018220b40470000f00c30018220b43970000003c03328220b40b6
  | 7, 2, 8 => 0xf00c06088010b40470000f8f403018220b40470000f00c060880c0b40470000f00cc9018220102b70023c03c03018220b40470000f00c063cc220b40470000f00c060882d0109170000f00c060882d244f970000000c30018220107560000f00c06088fa0b4047000e800c060882d0107570000f00c06088de0b40470000000c060882d0e47560000f00c3001822010bb70012403c030882d0103870000f478030c006088047
  | 7, 2, 9 => 0xf00c068f8220b40470000003c03018220703960000f00c060882d0120070000f018220b40402c1570000f00c220b40411038700003018220b4b301075700003018220b4043e47570000f00c060881c0104470000f00c060882d4cc0470000f00c060882d0101370000f00cca0882d0103870010803c030182d0104470000f00cca018220700470000f00cc9018220b40870000f00c06078220b40470000f00d14018220b4087
  | 7, 2, 10 => 0xf00c220b4043e43870000f00c060880402c2b70000f8fc03018220b40470000f00c300182239c0470000f00c30018df0880470000f00c060b404110dc70000f00c060882d39c3970000f00c0637c220b43970000f00d7c018220b40470000f00c060882d1f49170000f00c060b4040ac447000000b003018220b40460000003c030c0220103860000f3a0030882d0103870000f3a003018220700470000003c030882d0e4386
  | 7, 2, 11 => 0xf00c1b018220700470000f00ca70184a088047000030c002018220b40470000f00c30018220f00470000003c030182d010446000cf03c6000c060b40470000f00c220b4040e07570000f00c060883c0b43970000f00c060881c010757000ef03c03018220b404700003018220b4041f47570000f00c060882d02c08700003018220b4041d4e570000f3a003018220b46270000f00ca7018220b40470000f00c220b4b3010387
  | 7, 2, 12 => 0x3018220b4041d5b770000f00c220b4041f43870000f00c060881c0107d70000f00dc6018220b43970000f00c060882d5140470000f0a4060882a0b40470000f00c060882d0124070000f00c060882d0106270000f00c060882d0114270000f00c06088520b40470000f00c06089920b40470000f018220a82d0101570000f00c06088d70100b70000f018ac0882d0101570000f00c060882d0116670000003c0301822011066
  | 7, 2, 13 => 0xf00c0608a410b40470000f2b803018220b4047000cf03c03018221000470000f00c060882a0102b70000f00c062b0220102b7000b103c03018221340470000f00c0674c220b40470000f00c060882d0101070000f00c060882d0108170000f00c063a8220b40470000f00c060887f0b40470000f00c060882d0117570000003c030c0222000460000f37403018220b40470000f00c0608a1e0700470000f018220b404020157
  | 7, 2, 14 => 0x3c030183c0b40860000f00c220b4040e1b970000f00c06089dd0b40470000f21003018220b40470000f00c060899d0b40870000003c030d4220b40460000f00cc90182d0104470000f00c06088040202b70000f00c0608a420b40470010800c060882d0107570011d03c03018220b40470000003c030c0220040460000f6e803018220b40470000f00c060882a0b40870000f00c062b0220b40870000f00c3a0181e088047
  | 7, 2, 15 => 0xf00c060882d0e5e170012403c030187c0b40470000f00c060892a010f970000f00d15018220b40470010803c030882d0103870000f00e43018220b40470010803c03018220700470000f00c060893c0b40470020203c03018220b40470000f018220b41c0101570000f00c06780220b404700003018220b4040ac7570000049003018220b47d60000f00d0d018220b40470000f00c060882d0106e7000cf03c03018220b4047
  | 7, 3, 0 => 0xf00c300184a0880470000f018220b4040559870000003c03018220b41360000f00c060882d010bb70000003c03018222dc0460000f00c06128220b43970000f47803018220b40470000f00c30018220101570000f00c061b4220b40470000f22406128220b40470012403c55018220b40470000f00c060882d0e41570000f224060882d01015700003018220b4041d5b270000f00c30018220b40470000f00c0e018220b4047
  | 7, 3, 1 => 0x3c45018220b40460000f00c060f0010b40470000f22403018220102b70000003c030192e088046000f803c03018220d00470000f00c060882d07008700003019590882d0107570000f00c7b018220b40470000f00c220b4040ac3870000f00c30018220103970000f00c290c0060880470000f00c06230220b40470000f00c29018220b43970000000c060882d0107560000f00c060b40402c4470000f00c30018220d8047
  | 7, 3, 2 => 0xf00c062b02d0104470000000c06078220700460000f00c060882d0211370000f248030c0060880470000f00c0637c220b40470000f24803018220b43970000f018220b4040e01570000f00c060882d0104770000003c030882d0103860000f00c068a8220700470000003c03018220700460000f00c8f018220b40470000f00c06088de0107570000f00c220b4040e14470000f00c067a4220b40470000f22403018220b4087
  | 7, 3, 3 => 0xf00c060882d010fc70000f00c06910220b40470000f00c060b4040204470000f00c060882d0101a70000f00c060883c0b404703c030a4060882d0107d80000003c06088040ac156000002c403078220b40460000003c03018220b46260000f00c06104220b40470012403c031b4220b404700003324060882d0107570000f18003018220b40a7000b103c060882d0101570000f00c060a82d010447000b103c4e018220b4047
  | 7, 3, 4 => 0x3c060882d0201560000f91403018220b40470000f00c060882d0216770000f00c06088040ac387
  | 8, 0, 0 => 0x4200f00c060882d011c0f00c060882d0107d703c03018220b4041d5c0f00c060882d2cc04703c03018220b4043e5c0003c030c00608804603ce800c060882d011c0003c03018220b439603c03018220b404111c0f00cca018220b40474900f00c060882d011c0f24803018220b404703c03018220b4040e5c0f00c29018220b404703c030184a0882d011c0f00c060882d010157
  | 8, 0, 1 => 0x3e00f00c060882d011c0f00c060892a0b40470000f00c060882d02180003c03018220102b62c40f00c060882d011c0f00c060882d0103870000f018220b40405580f22403018220b404703c03018220b41c011c0f00c060882d01008703c03018220a82d011c0f00c062b0220b404703c03018220b40402dc0f00cc9018220b40470000f00c060882d01180f00c060882d0102b7
  | 8, 0, 2 => 0x3c03018220f02d011c0f00c060882d39c04703c03018df0882d011c0003c030882d0103860000f00c060881c01180000c060882d01075603c030c0060882d011ccf03c03018220b40470000f00c060b40411180f00c06078220b404703c03018220042d011c0f00c060882d01091703c03018220b480011c0f18003018220b4047
  | 9, 0, 0 => 0x3c03018220b4046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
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
  | 0, 0 => 0xff007fe07ef000e0781e00cccc1b06db6dff00007fff8000ffe380000000000078007e00000000186d
  | 0, 1 => 0xffffff8000000000007ffd8000000078007ec00018781a7f00cc0006c06ccc001806db6d00cc007ec07ec00018001a6d
  | 0, 2 => 0xc0001878007e0000e000000000ffff80007fc00018001a6d3fffe7ffe59200f0e38000000000007fe07effffff87ff81
  | 0, 3 => 0xe078007e00ff00000000ff000000000000f0e380000000ffe3ffe07ec0cc1806da6df00000781e000000e0000000
  | 0, 4 => 0xf0e3ffe000ff001c7fffff00cc0306c06c00ffe0000000ccff1b000000f000fc781e7f00fce386c06c0000007fe000
  | 0, 5 => 0xffffff80027f0fff03f81e7f00f0e3e71df1ff00fc000000ff0f1c18e20ef00000781e00ff000000000000ff03000000
  | 0, 6 => 0xf000fc78007e0000e0781c7f00ff007fe00000f0e3e71d80cc00007fff803333e486db6d00cc007fe07e00ffe3fffdff
  | 0, 7 => 0xf1c671d8e0f0fe060fc71ff0018001a6df000fc000000cccc0306db6d00ffe3e71df13333e4f92492ff00ff801f81
  | 0, 8 => 0xcccc1b001a6d3fffe7ffe592ff0000781e000fff0387e18000f0e3fffdff00cc0306d96d00ff0078007e00f0e3e01c71
  | 0, 9 => 0xcccc1b06d96dff00007fe00000f0e3e700700000ffffe001ffff000000000000007fe0003ccce77ec512ff0000001a00
  | 0, 10 => 0xff00fc781e7ff000fc780000ff000006db0000c003061961ff0000780000f000fc781e00cccc1b06db0000f0007fe070
  | 0, 11 => 0xfff01c67027000000078007ecc0018001a6d00ffffffff8000ff03ffffffcccc1b06c06c00ff007fe07ecccc1b06db6d
  | 0, 12 => 0xc0cc1b06db6d00ffe380007ff0fffff81e7f0f00fc07e1ffff00007fff80ccc00306db61ff33fcf92692ff00fc7fffff
  | 0, 13 => 0xff001c001f81c0c01b061b6d00ff0006c06cf000fc781c7fff00007ffd800000e07ffdfff000fc07e180ff00ffffffff
  | 0, 14 => 0xe0671df10000e00000000000007fffffff001c7fff80cccc0306db00ff00ffffe07ef000007fff800fffff87e1ff
  | 0, 15 => 0xfc0067c07c00ffe386d96dcccc1b000000f000fc001a6df0fffc000000c33318813aedf0ffff800000c00018001a7f
  | 1, 0 => 0xcc33e486db12c00018001a000000e0601c71ffcc1b0000000fff0387e1ffc0ff18001a6df000fc001e0100f000670070
  | 1, 1 => 0xfff03ffe1fec0cc1b001a6dff00007ffffe00f0007f007effffe3800000ccfffb800000ffff007ffffef000fc781e7f
  | 1, 2 => 0xffcc1f06db6d0000e0781c7f00f0e3f8007ecfff1b87fbedf0fffc07fe01ffcc1b7fffedcc000006db00ff00fc781e00
  | 1, 3 => 0xcccc1b792492ccff1b06db6dffffff801f8100ffffffffff00ffe3fffd80ff000000007fc000f8781e7f0033e0f92492
  | 1, 4 => 0xf0e3fffdf1f000e0781e7fffffe3ffff800f0003f801feffff00001ffef0ff03f81e0000ffe07ffdffffff007fe07e
  | 1, 5 => 0xc000f8001a6dff00fc7fff80cc331b793b13fcccff7edf7f33c3071e3963ccfffb86db6d00cc03000000ffcc1b06db6d
  | 1, 6 => 0xc003671de100ffff87e1ff00ff037ffdff00cc037ffded0000e0601c71ffff1f87e380ffffffffe07e00ff00001f81
  | 1, 7 => 0x3000e4780412f00018001a6dffccff00000033cce486c4ecff001c00020000f0e38619610000007fe0000fff03ffffff
  | 1, 8 => 0xff00187fffedc00000001a0000cc0306d96dcc000006db0000ff0387e18000f0e398e20ef000fc001a00ff00fc781e7f
  | 1, 9 => 0xfffffff81e7f00ffe3f81c7f33cc1b7924edccff1b7fe07e00c00306d961ccff1b7ffb7ff0fffc7ffe7f00ff037fe07e
  | 1, 10 => 0xfce3e7ddfdf000fc781e7f0000fc78007f0fff0387e180ffff1c7fe27ecc000006db61ff000006c000ffffff801a6d
  | 1, 11 => 0xf0f0ffff1fff00f0e3ffffffffff03ffff800f000007e180f000fc781e7f00f0e3e7ddf1fffffff81e00ffccff7fffff
  | 1, 12 => 0x671d8000ff007fffff0000007fe07eff00ff801e01ff0f1c000000ccff1b86db6df00018001a6dcc001b06db01
  | 1, 13 => 0xfffffffffdffc0001800006c00000078187fcccc1b07fbedf00018781e7f00ff0067007000f0e3e7dffdfff0e3fffff1
  | 1, 14 => 0xffe3e7ddfd0000007ffdff0fffe3e7fdf100f003870180ff00fff81fffff0f1c18e200ff0018000000ff0f1c00e200
  | 1, 15 => 0xff007fe07fc00018061b6dc0c01b001a6d0033e4800012ff0f1c7fffffcc000067df8000c003061961ffffffffff80
  | 2, 0 => 0xc0ff180000000000e3801d8100ffe3fffdf100ff0067c07cc0c018061a6dcfff1b86db6d00fffff924ff33fffff924ff
  | 2, 1 => 0x3333e480000000ff0387e18000ffe07ffc7f00c00306196dff001c18e20e3330e0f9249000ffe3fffc7fffffffe71df1
  | 2, 2 => 0xf000fc781e7eff0f1c18020ef000fc7ffe7fc0ff187ffa7f00000000006c00ff03800000ff0f1c18e00efffffff92492
  | 2, 3 => 0xffff007fff80ffffe3ffffffffffffffe000ffff1b06db6d0fff0380000000ff03ffe07e00fce380000000f0e3fffff1
  | 2, 4 => 0xffcc1b7fff80f0c0ff7e1f7fccc00306db00ffffff86db6dffff0387e180f000fc781a7fffffff86db0000c00306db6d
  | 2, 5 => 0xfc781e7f00f0e3ff1dff00ffff80006d3333e4f92012ccff1b07fb6dccfcfbe7dffdffff1c000000f300fc793eff
  | 2, 6 => 0xf0e3fffdffffcf1f06db6d00f3e3ff3df3cc001b001b6dcccc1b7fffff00000006db6dff00fff93f9300ff007fe4fe
  | 2, 7 => 0x3333e4ffe592cfcf1b06fb6dff00007edf00ccf0e3e7dff1f00000781e7e00ff0000006c00ffe3e71dff00fce3e71df1
  | 2, 8 => 0xccc01b06db6df0ffffffffffffccff86dfedcc001b001b013300e480048000ff0007e000ffffff801f81ff00ff800000
  | 2, 9 => 0xffffff80007f00ffff800000ff00fc781fff000000000000ff001c18e20efffffc000000f000fc781ffffffffff8007e
  | 2, 10 => 0xffe3fff97ff300fcf81effffffff80020000f0e3e71dfdffc0037fffe1f333fcf93effff33e4ffff92330000792480
  | 2, 11 => 0xf0e3e71ff1cfcc1b07fbed00ffe3e7fdf100f0e38000710000e3e01df1ffffff86c06cf000fc7fffff00f0e3800000
  | 2, 12 => 0xc000180000000000ff80000133ffe7f924920f0f0000e00000f0e3ff1fffcccc1b06db6d00c0e3861de1cccc1b06db6d
  | 2, 13 => 0x3333e4f924ffffcc1b06dfedfff0ffe71ff100fce3fffdfdc0001806db6dff00ff801fff000000671de1000000001f81
  | 2, 14 => 0x7e180c000fc001a7f3333e4ffffffff0f1c00c20cff00007ffb00ff00ff801f80ff00ff87ff8100ffff801fff
  | 2, 15 => 0xffff1b000000cccc1b001a00f000fc601e7d00ffffffe07f00ff0000007ec00000001a6100ffe3ffffff00f0e3801d81
  | 3, 0 => 0xcccc1b06db7f00ff007fe06c3f3fe4f9e49200ff00780000cccc1b061b6dcccc1b06db6ccccc1b06db6100ff007fe070
  | 3, 1 => 0xfff0386c100c0c003061b613333e4f804123300e4f92492ff00007ffe00fcccff781e7f00cc0006d86dccff1b06db7f
  | 3, 2 => 0xff03ffe1fe00f0e3e71df1ff00187fff80cfcc1b86dbedcccc1b06db6d00ffffe71dff00f0e380007100ff007fe07e
  | 3, 3 => 0xff0c1818e20c00fce3ffddffc0f0fbe71ffd000000001861ccfffbffffff00ffe3ff1dffff00007fff920000fc00007f
  | 3, 4 => 0x3f33e7f925920000007fffffffffff800000ff33e4f924920fff0387ff810fff03ffe592ff00007fff810f0003800180
  | 3, 5 => 0xf0e3ff3df3fff0ff80000000f0e3e71dff00000000007fff33fff93f9300ff007ec07e3300e4792492f000fc793eff
  | 3, 6 => 0x671df10000e3e71d81ffffff801fff00cc1b06db6dff001c000000000000781e7fcccc1b06dfed00cc1b06c06d
  | 3, 7 => 0xc0cc1806c06c00ffff80007e00ff037ff97fff00007fffff0000007fff80ff00ffffff81ff0000001f80cc001b06db6d
  | 3, 8 => 0xfc00fc781e7f33ffe4ffe4fe00330079201200f0007fe07ecccc1b06da6d000000792492f0fffc781e7f00ff007ffdfe
  | 3, 9 => 0xf0e3e71df1ff00007fff8000f0e3e7fdf1333ffcf9249ef0fffff81e7fc0cc1b001a6d00f0e3870180cccc1b06c000
  | 3, 10 => 0xccfc1b87dbedff00fc001f81f000fc00006cf0fffc7fe07efc00fc7edf7f0ccc0306c100ff031c1822023030e4f90492
  | 3, 11 => 0x33ffe4f9249200ffff80007ff000fc601c710033e4f9249200f0e3801861cc001806db0000ffe3e71df1ff00007f1f80
  | 3, 12 => 0xf3e7e71df3ff000067df80fccc1b06db6df000fc781e6dcccc1b00006c33f3e7ff3df30030e0e10490fcccff000000
  | 3, 13 => 0xe3800000ff0f1c00020e3033e479241200ff007fe1fec0001806da6d0fff0387e000f000fc7f1fff3333e4f93f93
  | 3, 14 => 0xcc1b00006d3fffe787e580fcccff06db6d0cff0307e10000f0e3ff1df1000f1c00000ecccc1b7edb7f00ff007f007e
  | 3, 15 => 0xcccc1806db6d330304182002cccf1f06db6f00ff0006c000c0cc18001a6df000fc781e7100ffe3fffdfeccffff86db7f
  | 4, 0 => 0xf0e3e104903333e4f9248000f0e3800000ffff1c7fe07e033300812080ffffff87e180f0ccfc7ede7f00000018e20e
  | 4, 1 => 0xf0001c18020effffffe71d80fcfcffffdfffcccc1b061961f0f0ffe71df1fffffffedf7fcccc0006db6cff00ff801b01
  | 4, 2 => 0xcc00007ffb00f000007f1f80ccfc1b67db7dcc0c1800c20cffffffe70070fff0e3ffff80ff00e07ffff1000f0018e00e
  | 4, 3 => 0xffff1b7fffffccfcfb86db6df0f0e3ff1ff1fccc1b7edf6dffffffe01c71f00000000000fffffffffffeffcc007fffec
  | 4, 4 => 0xffffff861961ff0000671d80f0ff007ffe7efcffff7fff7fff000018e200fff0e3800000c000f8601e7dcccc1b7ffb6d
  | 4, 5 => 0xfff0007ffff0fffffffffff1f00018781e6dccfcfb800000ffffffffffedf0f0fff81e7ffc00007edf00ffffffe7dffd
  | 4, 6 => 0xfffffffffb7f00000006c000ccfcfbe71df1ccccfb66df7dfffffffffe7ff0f0ff800000f0f0fc7f1e7ff000007ffe00
  | 4, 7 => 0xfff0ffffffff000000000000fffcfbfffffdffffffffffffcc0000000000fffffc7fffffffffffff1fffcccc1b67dfed
  | 4, 8 => 0xfff0e3e71df100cc007fe06cccff007ffb7ef000e0781e7100000078000000cc00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaa82d5b580aaff547fea7ef055fd7a5e7fcccc3b2edb6dffaa82ffffa4ffffffd5b5dba055547a4a7ec044392a5a6d
  | 0, 1 => 0xffffffd5b5dbffaa82ffffa4e0557d7a5a7fe0557d7a5a7f88cc102eca6ccccc3b2edb6da8dd547eca7ec044392a5a6d
  | 0, 2 => 0xe0557d7a5a7fffffffd5b5db00557d00005be0557d7a5a7f3fbbc6d5a592ffffffd5b5dbaaff547fea7e5faaab85b581
  | 0, 3 => 0xf055fd7a5e7faaff5455a05affffd6d5b5da55f0ebc515d1ffffffffffffc8cc392eda6dffaa82ffffa4f055fd50145b
  | 0, 4 => 0xfffaebfffff50000002a4a24cccc3b2edb6dffffffd5b5dbeeff7f55b15bf055fd7a5e7fddfcfbefdffdffaa82ffffa4
  | 0, 5 => 0x557d00005b0faa02afeba455f0ebe71df1ffffffd5b5dbaa0f1418e20ef000807a5e24ffaa82d5b580ffffffd5b5db
  | 0, 6 => 0xf055fd7a5e7ff055fd7a5e7faaff547fea7e55f0ebe71df1ffaa82ffffa43333c4fb6eb6aaff547fea7effffffffffff
  | 0, 7 => 0x55a596e71daa5a5ae962bc71ffeebbffffedf055fd50145bcccc3b2edb6dfffffff7bdfb3333c4d124925500ab801581
  | 0, 8 => 0xcccc3b2edb6d1faa8285a580ffaa82ffffa40faa0285a180ffffffffffffcccc3b2edb6daaff547fea7e55f0ebe71df1
  | 0, 9 => 0xcccc3b2edb6dffaa82ffffa455f0ebe71df1aaaa297fea25ffffd6d5b5daaaaa007fea243c99c6548512ffaa82ffffa4
  | 0, 10 => 0xf055fd7a5e7ff055fd7a5e7fffaa82ffffa455e0abe71de1ffaa82ffffa4f055fd7a5e7fcccc3b2edb6daafa407fea74
  | 0, 11 => 0xf040670870aaff547fea7ecccc3b2edb6d00557d2a4a7f0000002a4a24cccc3b2edb6dffffd6fffffeffeebbffffed
  | 0, 12 => 0xcccc3b2edb6d00557d00005bffffffffffff0fff7f85a1dbffffd6fffffeccc82b2edb653333c4d12492ffffffffffff
  | 0, 13 => 0xc4c43b2e5b6daaff547fea7ef055fd7a5e7fffaa82ffffa4fffffffffffff055fd50145b5500abaa5fa5
  | 0, 14 => 0x55f0ebe71df155f0ebc515d10000002a4a24ffaa82ffffa4cccc3b2edb6d5500abaa5fa5ffaa82ffffa40fff7f85a1db
  | 0, 15 => 0x88fc506fca7cffffffffffffcccc3b049149f055fd7a5e7ffafffd55b45bc36639ab7aedffffffd5b5dbc0557d2a5a7f
  | 1, 0 => 0xcc99462edb36c044392a5a6d55f0ebe71df1ffeebbd5b5c90faa0285a180eaff7d7ffa7f5000a900140100f040670870
  | 1, 1 => 0xafff56ffebfecccc3b2edb6dffffd6fffffea0f5547f4a7effffffd5b5dbffffffd5b5dbffffd6fffffeffffffffffff
  | 1, 2 => 0xcccc3b2edb6dfffffffffffff5f5ffff5fffcfee3baffbed5aaaa905b401ffeebbffffedcc88022edb24ffffffffffff
  | 1, 3 => 0xcccc3b049149eeff7f7ffb7f5500ab80158100557d2a4a7fffffffffffffffaa82d5b580f055fd7a5e7f3333c4d12492
  | 1, 4 => 0xfffaebfffff5f055fd7a5e7fffffffffffffa55556fa4bfe5555d68015daf000807a5e24ffffffffffffffffd6fffffe
  | 1, 5 => 0xf055fd7a5e7fffffffffffff66336f513113fcddff7edf7f66c32f363963ffffffffffffcccc3b049149ffeebbffffed
  | 1, 6 => 0x55e0abe71de100557d00005bffffffffffffffeebbffffed5050e9621c710faa0285a180ffffffffffffaaff5455a05a
  | 1, 7 => 0x3011c4500412f055fd7a5e7fffffffd5b5db99cc90aeceec00000000000055f0ebe71df1aaff547fea7e0faa02afeba4
  | 1, 8 => 0xffeebbffffedc000002a5a24ffeebbffffedffaa82ffffa40faa0285a18055f0ebcd57d5f055fd7a5e7fffffffffffff
  | 1, 9 => 0xffffffffffffffffffffffff3366b9d124c9eeff7f7ffb7fccc82b2edb65eeff7f7ffb7ffafffd7ffe7feeff7f7ffb7f
  | 1, 10 => 0xddfcfbefdffdfafffd7ffe7fa0557d7a4a7f0faa0285a180aaff547fea7eccc82b2edb65ffaa82ffffa4ffffffffffff
  | 1, 11 => 0xf5f5ffff5fff55f0ebef5ff5ffaa82ffffa40faa0285a180f055fd7a5e7fddf8ebefdff5ffffffffffffffffffffffff
  | 1, 12 => 0x55a082e71da0aaff547fea7e0000002a4a245500ab801581aa0f1410a00acccc3b2edb6df044b97a5e6dcc882b2edb25
  | 1, 13 => 0xffffffffffffc044392a5a6de0557d7a5a7fcccc3b2edb6df055fd7a5e7faaff5477a87a55f0ebef5ff5fffaebfffff5
  | 1, 14 => 0xffffffffffff0000002a4a245ffaebe7bdf105a002850180f555fffa5fffaa0f1418e20effeebbd5b5c90a0a0000a000
  | 1, 15 => 0xaaff547fea7ec4c43b2e5b6dc4c43b2e5b6d001144000012aa0f143aea2edda882efdfa444c02b261961ffffffffffff
  | 2, 0 => 0xeaff7d55b05b5500ab801581ffffffffffffaaff547fea7ec0c4392e5a6dcfee3baffbed00557d00005b3377fdd124db
  | 2, 1 => 0x3333c4d12492000000000000fafffd7ffe7fc4c43b2e5b6daa0f1418e20e3332c0d12490fffffffffffffffffff7bdfb
  | 2, 2 => 0xf055fd7a5e7faa0f1418e20efafffd7ffe7feaff7d7ffa7f8044102a4a6c000000000000aa0f1418e20effffffd5b5db
  | 2, 3 => 0xffffd6fffffeffffffffffffffffffffffffffffffffffff0faa0285a180aaff547fea7eddfcfbc595d955f0ebef5ff5
  | 2, 4 => 0xffeebbffffedf4d5ff7e5f7fccc82b2edb65ffffffffffffffaa82d5b580f055fd7a5e7fffffffffffff44c02b2e5b65
  | 2, 5 => 0x557d2a4a7ff5f5ffff5fff00557d00005b3333c4d12492ceee3b2ffb6dddfcfbefdffdaaff5455a05af377fdfb7eff
  | 2, 6 => 0x55f0ebef5ff5eecf3f3efb6f77f3eff73df3c4443b2a5b6dcccc3b2edb6d0000002a4a245500ab801581aaff547fea7e
  | 2, 7 => 0x3333c4d12492cece3b2efb6dffaa82ffffa4ddf8ebefdff5f055d47a5e7eaaff547fea7e55f5ffe71dfbddfcfbe79df9
  | 2, 8 => 0xcccc3b2edb6dffffffffffffddccbbaedfed44002b0011011100808004800aaa0005a000ffffffd5b5db5500ab801581
  | 2, 9 => 0xffffffd5b5db00557d00005bf555fffa5fffa0555450005a000000084204ffffffd5b5dbf055fd7a5e7fffffffffffff
  | 2, 10 => 0xfffffffffffff155fdfa5effffffffd5b5dbd5f4fbef5ffdffeaabffffe5f377fdfb7effffbbc6ffffb6332280d12480
  | 2, 11 => 0x55f0ebe71df1cfee3baffbed5ffaebe7bdf155f0ebc515d15550ebe21df1fffffffffffff055fd7a5e7ffffaebd5b5d1
  | 2, 12 => 0xc044390010490000290000013333c4d124920a0a0000a00055f0ebef5ff5cccc3b2edb6d55c0aba61de1ecdd7f7edb7f
  | 2, 13 => 0x3333c4d12492ddccbbaedfed55f0ebe71df1fffefbfffffdc044392a5a6d5500ab80158155e0abe71de1000000000000
  | 2, 14 => 0xc0557d2a5a7f3333c4fb6eb6aa0f1418e20effaa82ffffa45500ab8015815500ab80158100557d00005b
  | 2, 15 => 0xffffffd5b5dbcccc3b2edb6df055fd7a5e7faaff7d7fea7f00555400005ac040292a5a65ffffffffffff55f0ebc515d1
  | 3, 0 => 0xcccc3b2edb6daaff547fea7e3b3bc4d1a492aaff547fea7ecccc3b2edb6dcccc3b2edb6dcccc3b2edb6daaff547fea7e
  | 3, 1 => 0xfaa0285a180c4c02b2e5b653333c4d12492110080800480ffaa82ffffa4fcddff7edf7fc8cc392eda6dccdd7f2edb7f
  | 3, 2 => 0xafff56ffebfefffaebf7bdf1ffeebbffffedcdcc3baedbedeeee3b7ffb6d55f5ffe71dfb005069000051aaff547fea7e
  | 3, 3 => 0xaa0e1018e20cfdfdffffdfffd5f4fbef5ffd404029221861ffffffffffffffffffffffffffaa82ffffa400557d00005b
  | 3, 4 => 0x3733c6d125920000002a4a24ffffffd5b5dbffbbc6d5b5920faa0285a1800faa0285a180ffaa82ffffa4050002800180
  | 3, 5 => 0x55f0ebe71df1ffffffd5b5db55f0ebe71df10000000000007733efd13593aaff547fea7e3333c4d12492f055fd7a5e7f
  | 3, 6 => 0x22082055a0abe71da15555ff8015db0044392a4a6d0000000000000000002a4a24cccc3b2edb6d88cc392eca6d
  | 3, 7 => 0xc8cc392eda6d00557d00005beeff7f7ffb7fffaa82ffffa40000002a4a24ffaaabffffa555008280158044002b2a5b25
  | 3, 8 => 0xfcddff7edf7fbbffd4ffeefe223344512012aaff547fea7ecccc3b2edb6d000000000000fafffd7ffe7fffffd6fffffe
  | 3, 9 => 0xf5f5fff71dfbffaa82ffffa455f0ebe71df13337d4d1249af055fd7a5e7fc044392a5a6d55f0ebc515d1cccc3b2edb6d
  | 3, 10 => 0xcdec3bafdbed5500ab801581f055fd7a5e7ffafffd7ffe7ffcddff7edf7f0c88020481002203041020023131c4d10492
  | 3, 11 => 0xbbffd4d5a4da00557d00005bf055fd721c7b00114400001255f0ebe71df1cccc3b2edb6d55f0ebe71df1ffaa82ffffa4
  | 3, 12 => 0x55f1efe71df3ffaa82ffffa4fcccbb7edf6df055fd7a5e7fcccc3b2edb6d77f3eff73df31130c0c10490fcddff54955b
  | 3, 13 => 0x5500ab80158100051400000a3233c4512412aaff547fea7ec8cc392eda6d0faa0285a180f5f5ffff5fff3333c4d12492
  | 3, 14 => 0x44390000491faa8285a580fcddff7edf7f0eaa0205a100f5f0ebff5ff500051400000aecdd7f7edb7faaff547fea7e
  | 3, 15 => 0xcccc3b2edb6d220304102002cccd3f2edb6faaff547fea7ec8cc392eda6df055fd7a5e7fffffffffffffccdd7f2edb7f
  | 4, 0 => 0x55f0ebc515d13333c4d12492f5f5ffd515dbaaff547fea7e032200812080ffffffd5b5dbf8ddfd7ede7f000000084204
  | 4, 1 => 0xa0051418420efffffff7bdfbfdfdffffdfffcccc3b269969f5f5fff71dfbffffffffffffcccc122edb6c5500ab801581
  | 4, 2 => 0xeeaa027ffb24f5a082ff5fa4ccfc7b6fdb7d880c1008c20cfffffff7bdfbfffaebfffff5fffaebfffff5aa0f1418e20e
  | 4, 3 => 0xffffffffffffddfcfbefdffdf5f0ebff5ff5fcccbb7edf6dfffffff7bdfbf00080501400ffffffffffffffee92ffffec
  | 4, 4 => 0xfffffff7bdfbffaa82f7bda0faffd47ffe7efeffff7fff7faa0a0018e204fffaebd5b5d1d054f96a5e7deeee3b7ffb6d
  | 4, 5 => 0xfffac2fffff4fffffffffffff044b97a5e6dddfcfbc595d9fffffffffffff5f5ffff5ffffc88827edf24ffffffffffff
  | 4, 6 => 0xffffffffffff8888002eca24ddfcfbe79df9dcdcfb6edf7dfffffffffffff5f5ffd515dbf0f5fd7f5e7ffaaa807ffe24
  | 4, 7 => 0xffffffffffffaaaa0055a000fffefbfffffdffffffffffffcc8802049100ffffffffffffffffffffffffddecbbefdfed
  | 4, 8 => 0xfffaebf7bdf1aaee107fea6ceeff567ffb7ef050e97a5e75a000007a4a2488cc10048048
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 582 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 582 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 582 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 582 then wireAt i else 0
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
  | 6 => 93
  | 7 => 67
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc060a091bd15572dbafd75fcb749d50ab2a179deb258d772aee36e06aeb1faadae129a99a89a1b07a85cec60a3a81e18a074b5ca9e626cf09bb3769b97b4d8af9508b3e092d67fed92c61ebb92c42ceb902d5b0c8ce6acb37f3bfced7ced81b67baeb68b7953bfa7783a65af730ae2ca6e0a654a6d55df3e6b0e643e69904ec961d2dd3a5caf2cd359e1e4e458814a3c56e3c45a547ca7b251b439c450042a014da559464a33b8c749aef55f486c406145f765604389e2583a4ffc3c38132deb338dc01b310d147d2ad2ef2123a8da9420d3d9321ec9a2f71acafc521a5d572717951258138fa7f910dcc7690eccb7400d8687440a5bbb060a4b7ec008c07176
  | 6, 1 => 0xfba0428cfb9a71fefad3ffe0f6ddde78f65e2a99f582bca8f322257ff2f600f9ee27f9cdecdb2a90ea77d118ea0c083be800842de59a4bdce0b0c46fded432d1de3480bcdc0a71e8db2c04c2d9a8cf76d96a2915d897976bd5d1e85ed3ca8f6fd148d45acf6ae6fbca5ff633c67bd8d5c0eb8503
  | 7, 0 => 0xfba0a51cf9554771f303c3f4f29bf981efb5a3deeee8ad45ee9b0dd6ec58a0dbe4386609dc5b1b28da5e734ed0e21cd5d07dc621c629c73fc0a94172c09467eaba2b822db275c1e6adf473f8ab7128a0a8845e94a837e8f9a0e187959839f57d967edfc892a935379244de83924276378f3934cb868acfaf8547b5508130b34b7adb1b246bbf6b7e6874221a6650e12d62a89ff75db7a25f563a36374c9baf514c86d5c94b36c4a049c137dd470ecdb244efaef6448b58424488eff63e22f7d83b8c25f93661bf253092a0e22cf45da32955dcb128f185fd21da3c201c91f0b51972832318bc18ae159b56a60e62c7b30d31a8270626d8910346c6ec002f4827
  | 7, 1 => 0xff33d146fd1304b1fbadfa39
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 6, 1 => 0x0
  | 6, 2 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 393 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 393 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)))))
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
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1414 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1408 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1414 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688)))))) (range_split (range_split (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split z6_832 (range_split z6_848 z6_864)))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))))) (range_split (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split z6_1184 (range_split z6_1200 z6_1216)))) (range_split (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312))) (range_split (range_split z6_1328 (range_split z6_1344 z6_1360)) (range_split z6_1376 (range_split z6_1392 z6_1408)))))))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 836 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 836 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 46 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (18432371810151432192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_102262__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_102262__k11_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282061496063090442141395749439537152 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340017245453321932243275563192943640576 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18432371810151432192 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 9) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_102262__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_102262__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 7 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 9
    ⟨fun i => (39 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (29 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_102262__k11_aux
theorem PEqualNP.Outside.V_meta_102262__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063090442141395749439537152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063090442141395749439537152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_102262__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_102262__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
