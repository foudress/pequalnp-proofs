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

namespace PEqualNP.Outside.V_meta_112421__k12_aux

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

end PEqualNP.Outside.V_meta_112421__k12_aux

namespace PEqualNP.Outside.V_meta_112421__k12_aux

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

end PEqualNP.Outside.V_meta_112421__k12_aux

namespace PEqualNP.Outside.V_meta_112421__k12_aux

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

end PEqualNP.Outside.V_meta_112421__k12_aux

namespace PEqualNP.Outside.V_meta_112421__k12_aux.PermInputs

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

end PEqualNP.Outside.V_meta_112421__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_112421__k12_aux.TableSearch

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

end PEqualNP.Outside.V_meta_112421__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_112421__k12_aux.BaseMask_aux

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

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xeeeecccc88880000eeeecccc88880000eeeecccc88880000eeeecccc88880000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff0f000f0000000fff0f000f0000000fff0f000f0000000fff0f000f0000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfefecccc88880000fefecccc88880000fefecccc88880000fefecccc88880000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffaf000f0000000fffaf000f0000000fffaf000f0000000fffaf000f0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffcfcccf0000000fffcfcccf0000000fffcfcccf0000000fffcfcccf0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffeecccc88880000ffeecccc88880000ffeecccc88880000ffeecccc88880000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffefcccf8880000fffefcccf8880000fffefcccf8880000fffefcccf8880000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_51
def pairsG : List (Nat × Nat) := [(2, 34), (3, 19), (3, 35), (17, 19), (17, 49), (18, 19), (18, 50), (32, 34), (33, 35), (33, 49), (48, 49), (48, 50)]
def r1sG : List Nat := [2, 3, 3, 17, 17, 18, 18, 32, 33, 33, 48, 48]
def r2sG : List Nat := [34, 19, 35, 19, 49, 19, 50, 34, 35, 49, 49, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36297057047330]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1a0c4eb2
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000a000a000a000af000f00000000c000c000c000ca0000000a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831ef80067018
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73efd59ef63a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (20, 28), (20, 52), (24, 28), (24, 56), (36, 44), (36, 52), (40, 44), (40, 56), (48, 52), (48, 56)]
def r1sG : List Nat := [12, 12, 20, 20, 24, 24, 36, 36, 40, 40, 48, 48]
def r2sG : List Nat := [28, 44, 28, 52, 28, 56, 44, 52, 44, 56, 52, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [22042379562012, 44032411049004, 26474987402268, 39668522163252, 39634297166892, 26440493444124]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x729331ec19c518d4
  | 5, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11001100110011008888888800000004444000044440002020202020202020011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6a146884
  | 5, 0, 0 => 0x6a14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x333fc0c3c0cfccc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb77feaebd5df488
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 6 := by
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

theorem low_60 : Lower dom_60 roots_60 goal_60 6 := S_60.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 34), (3, 19), (3, 35), (6, 38), (7, 23), (7, 39), (17, 19), (17, 49), (18, 19), (18, 50), (20, 52), (21, 23), (21, 53), (22, 23), (22, 54), (32, 34), (33, 35), (33, 49), (36, 38), (36, 52), (37, 39), (37, 53), (48, 49), (48, 50), (48, 52)]
def r1sG : List Nat := [2, 3, 3, 6, 7, 7, 17, 17, 18, 18, 20, 21, 21, 22, 22, 32, 33, 33, 36, 36, 37, 37, 48, 48, 48]
def r2sG : List Nat := [34, 19, 35, 38, 23, 39, 19, 49, 19, 50, 52, 23, 53, 23, 54, 34, 35, 49, 38, 52, 39, 53, 49, 50, 52]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [40712350536482, 52867124958001, 40776538202676, 24280258650643, 23120432931347, 36297122460706]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2f36c9b6
  | 5, 0 => 0xfc6186b55ed8739927b801ee2352f7d623419d7911927a611081c776
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003300330033ff000000ff0000f000f000f000f0aa000000aa0000ff00ff00000000fa000000fa0000cc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0x55005500550055fc00fc00fc00fc00000000ff00ff0000ff000000fffa00fa00fa00fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3651c536b1056510a5351095368105365075365145
  | 6, 0, 0 => 0x365105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffce60701ff0078f8700018c0ffc000001f30000c67e3318f6
  | 0, 1 => 0x1cce7091e3f9f801fffc7f007e3f7cfe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb50a407a9ff4a78f8706239d2ffeb56da9f7492bd6fe7339f6
  | 0, 1 => 0x18cc609deffbf800a5482b005b7f7dfe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x11472ea5
  | 5, 0 => 0xa5e2e6eb959f1d2c236d2b7b0f146716
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (13, 29), (13, 45), (17, 49), (20, 28), (20, 52), (21, 29), (21, 53), (24, 28), (24, 56), (25, 29), (25, 57), (33, 49), (36, 44), (36, 52), (37, 45), (37, 53), (40, 44), (40, 56), (41, 45), (41, 57), (48, 49), (48, 52), (48, 56)]
def r1sG : List Nat := [12, 12, 13, 13, 17, 20, 20, 21, 21, 24, 24, 25, 25, 33, 36, 36, 37, 37, 40, 40, 41, 41, 48, 48, 48]
def r2sG : List Nat := [28, 44, 29, 45, 49, 28, 52, 29, 53, 28, 56, 29, 57, 49, 44, 52, 45, 53, 44, 56, 45, 57, 49, 52, 56]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [23146202934300, 45136233962540, 27578793997340, 52953275771960, 52936163011636, 40772345535540, 27544316357660, 52884287855672, 40738120342572, 27544433996060, 52867175095348, 45136620040492]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 22
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x678adfb9
  | 4, 0 => 0x4ea45cec3bff64df3153dedc0e6b27ea
  | 5, 0 => 0xf584a51deca725adaeea35628b84ec7a59e07bb94e35894743e2c35c3be1a01d37090430367fbd943544ae213426683c33ea9e1331adf2562b871bff22a464bc1bde044016d8fd21120450360fac7ac70a972e0002178655
  | 6, 0 => 0xc2be4c71b9bca21d938a2981782e51cd6921a5eb6888f6dc433ec29130ead96726460bbe20f2b41e1acbddc7
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000003300330033000000888888888888888b300330033003300c0c0c0c0c0c0c0c3333000033330000ccc8ccc800000003000300030003000
  | 0, 1 => 0xcccccccccc00cc02222222233333333cc888888cc88888b222322232223222cccccccc00000003332333233323332cccc0000cc000003300330000000000
  | 0, 2 => 0xcc00cc00c000c000011001100110011ccccc0c000000003232323232323232c0c0c0c000000000000000033333333ccc0ccc0ccc0ccc3030303030300000
  | 0, 3 => 0x33333300333333000c0c0c0c0c0c0c0c000333300003333cccccccccccc000332233223322332200cc00cc00cc00cf322000033220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x5894044a0654398654104834
  | 5, 0, 0 => 0x865cc940b16879502c5820d40b15c65502c441d9415110655008941c940b1128055889301580220dd2502c5101540b11205503c4819540b1106e502c4d20d40b111835
  | 5, 0, 1 => 0x2c4a20d40b15079502c45ee540419792506ce41955623e8836
  | 6, 0, 0 => 0x162890656dac4419596220cbd6008832c956220cbc65f84419596239065602c432e556220c05602c44a0d56220e656
  | 7, 0, 0 => 0xb110655
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe000000f078006673383c1e0f01e0f7f007fc07fc00000000f
  | 0, 1 => 0xffff078ccfffc667f3833399ffff0000ffffff803c003c0000
  | 0, 2 => 0x1e0007f03018387800033f9ff01e0000007ffc7fbfde03c1e0
  | 0, 3 => 0x7f07ffff87c203fe00ffffff80fcfe7f87c3e0001f90
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf55aa84f57abce673393d5eaf4be5f7faaffd7ffeab4154aaf
  | 0, 1 => 0xffffff9cceef6f67f7a777bbffffaad7ffffffd57feb3d540a
  | 0, 2 => 0x9eaf57a020103ffeab4f7fbff4be0a50002a977fbfde97cbef
  | 0, 3 => 0x7fffffed0682015400affffffdfdfefd8542a16a3fb5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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
  | 5 => 11
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf6b9c127cb975cf18141b8e2653667d861c1332d52ea82a34996b8ec2de2902e2baa31591698f794163a46dc
  | 6, 0 => 0xe3c1d732c2a4578ba323d1d6653667d836487f012f8f29321944d73e03425ce7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21000000a100e100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xbbba4
  | 6, 0 => 0xaaaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 34), (6, 38), (10, 42), (12, 28), (12, 44), (14, 30), (14, 46), (18, 50), (20, 28), (20, 52), (22, 30), (22, 54), (24, 28), (24, 56), (26, 30), (26, 58), (32, 34), (36, 38), (36, 44), (36, 52), (40, 42), (40, 44), (40, 56), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [2, 6, 10, 12, 12, 14, 14, 18, 20, 20, 22, 22, 24, 24, 26, 26, 32, 36, 36, 36, 40, 40, 40, 48, 48, 48]
def r2sG : List Nat := [34, 38, 42, 28, 44, 30, 46, 50, 28, 52, 30, 54, 28, 56, 30, 58, 34, 38, 44, 52, 42, 44, 56, 50, 52, 56]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [39677145652276, 28682600592412, 28648106634268, 44135892923436, 39677144605236, 44092370985528, 39642919084588, 52871485465140]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 2
  | 5 => 10
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf008cc644a0cea8d
  | 5, 0 => 0xda29c5d9915cd8776735fba74bb708f84040876831c95a622e345f44289078e8226651e70d4f1233
  | 6, 0 => 0xb88e7d9fa4e5cfac616ad6cd20b8053b1a3d9d911a38d81412ad228502274ca8
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa00015541554155415542a8000002a8000005000500050005000aaaaaaaa0000000154014001540140028280000282800004444444444444444
  | 0, 1 => 0xaaaa0000a0a00000000000015555555622222222aaaaaaad444544454445444a0a0a0a0a0a0a0a154015401540154002828282828282828000555500005555
  | 0, 2 => 0x2a802a802a802ad555505055555050aaaaaaaaa0a0a0a15555555554015402a802a80000000005050500050505000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x650900a0188204
  | 5, 0, 0 => 0x1d4b6b94123c560500cea8014037a960519cab20180a5810e500cea5b54033a98b500d404a1403398805
  | 6, 0, 0 => 0x1d4b03946752c0e619d4b05586754560600ceb0554743a960619d4b201a633a9606
  | 7, 0, 0 => 0x33a9605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 29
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
  | 0, 0 => 0xe03fe007eff7e003c000000078ffc000000f0780003c0000cce7
  | 0, 1 => 0xe003c0000ffff003fffc00ccff0383de870f07cfc7c2147f007f
  | 0, 2 => 0xe3c3e0f8efffaffc3debfff07c1c00000000f78
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf23fea37eff7e903d4a0245578ffeab5e64f5784217ca093cce7
  | 0, 1 => 0xf23fea000552824f77bcb7ddff4b97dea74f57cb468214370057
  | 0, 2 => 0x62c2a0feefffafffffffffffff9d281512c5f78
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
  | 5 => 6
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xef7eb60c8a42ac83512dd5fe4a70dfc017b655ee0c99170a
  | 6, 0 => 0xef9457549e7b792b4a86810843894f773ee011902957f7c70c99170a01faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100e100a1000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8e4
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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

def isoMv_59 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 34), (3, 19), (3, 35), (6, 38), (7, 23), (7, 39), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 19), (17, 49), (18, 19), (18, 50), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (26, 58), (32, 34), (33, 35), (33, 49), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [2, 3, 3, 6, 7, 7, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 17, 18, 18, 20, 20, 21, 21, 21, 22, 22, 22, 24, 24, 25, 25, 25, 26, 26, 26, 32, 33, 33, 36, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 48, 48, 48, 48]
def r2sG : List Nat := [34, 19, 35, 38, 23, 39, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 19, 49, 19, 50, 28, 52, 23, 29, 53, 23, 30, 54, 28, 56, 27, 29, 57, 27, 30, 58, 34, 35, 49, 38, 44, 52, 39, 45, 53, 42, 44, 56, 43, 45, 57, 49, 50, 52, 56]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [40712350536482, 45239699518508, 52884369777201, 27552906751004, 24280258720019, 52871485465140, 23154792868892, 40746725679660, 52867124958001, 23154792669971, 45191898800696, 52854223345442, 45144839299628, 52884287855672, 45144824353578, 28682600592412, 52867175095348, 40776673010228, 40776674054964, 52936163007540, 45127575221282, 28678305358355, 27552906289683, 52867192329009, 23154977219091, 52953275767864, 45239699518498, 45144823897132, 40776775045922, 52888598225464, 23154977415699, 40746727250988, 23154977677843, 52841422525218]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 117
  | 6 => 1292
  | 7 => 2015
  | 8 => 453
  | 9 => 25
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xce9fef58731a2243
  | 4, 0 => 0xb5eb5cd25e3d3f9952052f3e117129e7
  | 5, 0 => 0x67b0df5a653bf3c0649d56676403262862b3d04c6100b81b60a3e79f5e2a880259a5dbe55865ddcd560fbf6d5608d97f5462d1f8521dedb151a40ceb5046fd854ea35def4df3a85549c1ce5c489d2c86471246ae4482e2533fafff443ee2bba839c8aaa838444d8035b2a46b34c9254432dec1333237ed2d311654873110528d2fa5bdb12f85125b2f747ac52e18e8272bcfef962ab7904529daf75c2919ac5c28cbb05327818dc7270c419f24de99662293605b210a7bbb1faee1961d7c95011bc771ce1b4c18541a3c32851418c9bb1284bb190ed5bfce0d98ea840d9660ab0be9635c0aa1567f085356be07ede7d107ed541807a070a506374e1200df2f26
  | 5, 1 => 0xfdd51075f8dccd6ef8001c75f54c7492f1ce14c3edb98bc3ea6b86f1e555c23ade9331e1de709c6ddcfafcf7dc05bf1ed886d256c567ba3cc457eadfc41394ddc1b00f2bc1053be0bc90efd0b2730a4bafe1e2d5ab7563eea653c067a10e7a289eada2b69d88f90999ea293499c6a77d98fcddf69532af4a9380c2c98f4176b68dd8d2c58af03b6089778d5d88e6ddf4881cf3908614a5d0822e7599809847747fe4f69f7ddb36f17d0105417c13c79d77c0c6b574ac73ab6eedfd756ddb9c206d9dbb006d29421d694630156937153f67d942d0
  | 6, 0 => 0x61d66e80614c9ff06071a8105f8641705f74ccd05f3752405ada71c057edfab0578731d0559f6f2053e1126052fc39805250efe051d64840505ecbc04d08f6604cb16cb04ab5bb5047b02f80468a34704646770044c50f704342cc5043413fe040d3e0404038f90040225c903ddfe9703770d530366babb035a2eed03580c470348ace5032181de03093f300302f81802ed76e002d62fe402961dfe0282416a0281093e0276619a025c9cc3024ef6880220f75e021e56b00210f4fd020b623c020a15ee0207ae4701e272b901a52c7f018e002301766d81013b1117013248aa012f6c7d01236b36010e27a600eda6d000bf18a7008a45b1006f1430003609f0
  | 6, 1 => 0xd2344540d18857c0cf03a770cbfa4d10c4cb7f20c432ff80c05aa5d0bd88d5a0bc24eb10b8dbacc0b78f2cf0b1419d90ae672ed0aa1e3fc0aa1a23b0a85c5fe0a452e680a247bf20a0ee6d00a09563509fa4f0909ec5cc609b104fc0980610709540cea0950fac8094c31780942b7010932f11108f12b6408d7f62e08a5139b08a2c072089cf63d088b9c3708617515085d7afa085988c5084b4cfe08398e8408393fc00830d45e07f2277f07d7695207d1776507d0680207815111077a496707522af6074337dc07425ffb072b87450728c521071cc81007185c18070e33ad06c31f2506b3bbf9067f2f7606712378066d3f06065e383c064b4e8c061ec7a9
  | 6, 2 => 0x15626a95155200fa1534539615341b65151633271511a0eb14dc884914c27d3213ecf13913d2ec6513adf7bc12faf3b412f1e78d12c7831012b7be2112b59481129fea29128df75a126dc1e9123931b2121565aa1214d7901206649d11f44398119459bb118ac70011274d23111518fd10fdcf4610fb918b10b0f08810aa11df10a3b788109a170e1060ff8e10592d601032b373100880620fe024cb0fb1791d0f9a1f1c0f7f49c50f7878690f4f35650efec3cd0efd143c0eea3f120ee48bb40e5b5cfe0e54c2180e22ae350e2146200e077a7c0dff82120de108610dcdcf9e0d892b870d857c160d7bf7b10d60b27f0d54aa000d397a6a0d2c1f930d289392
  | 6, 3 => 0x1dde58651dc207701dbce7291d4bb1b41d31115a1d20eb931ce17dde1cd9d9451c4018e91c3740df1c1d679d1c09f7011bf3f5c91bb9f6c01b96e7a11b663ed11b6061531b32c92d1afba9e41af56c211aeffb091ae554351ac02f211aace10f1a89bcee1a4661f41a402e661a2c019b1a24a5611a23d4d419ec87bf19504bf519339620192ae4a3191751fa18fd585f18f0cf6818e3578118d5651618d0a23918842e35186a2fa01823fdfb181d4a6e1804400517d7dd8917bfa93317b8a2fa17b5b07c1783d36c177c24c6176e3fc1175ca5f4173f9e601725f123170b83b116e264bc168943261662dfaf160d7c78160be5361603466915e9940615bdb848
  | 6, 4 => 0x266854a5265dad9a2639657f260acc7c25eb7b9e25e1dcf9259f769a2555f47224ef265b24c5a89e2490c42f248fac64241c727023f9e6c423cd54fa23ca12c7237418fc2369c365235c4255234953f3232c20482329397622f1403122e4e37422de1dcb22d4d29022d3c4e0229f60a4228c747b22823627227c8dde226fd39c226f914022649c5e2255fcb9220e1619220861912205afbb21a14247217163b72140a831211a9ea920eaaf4e20d3e93f20b229b820accd4d209b5dd3204c510f202215df2014f6ab1ff2102c1fde28751fd2fb781fabac5e1f34edcb1f32b6a61f149ae31f0f08451efc13d11eac3ca61e6a72491e3b0c0a1e3308ee1e06cafd
  | 6, 5 => 0x30e3981a30d0e7f730bf0f1130835c2a307f9037304df4553044469a30372dd2302988833008d22f3005149d2f6b818d2f422ef02f3aa9432f2226eb2f19cddd2f1612dd2eeeeb3f2eb31cad2eb288b42e5e27602e3fd1282e0e51102e0e27082dc19d542d770d502d6b5a9d2d02c8e62ce91d332c84f2ec2c62e6d52c4600972bedc5d12bd0e1a52b7cc0a02b5c24492b5107eb2b2b2b1b2a9652ee2a8d3c732a5f7e5529b02030299c90d6299b2d26298c2afd29711cf9291e233d290a4312289ee267288b2e66284a6fc1281db7522801900927ea373d27d00ee027b965642791efa1278c9c2d26ff986526ff6e5d26fe2bb826f2ed6a26b2e4a9269f3657
  | 6, 6 => 0x3812fde3380d3db8380ac51037ec5b7937ceffd437b0a89237a8a9a9379a7acf375335f43747122337279ed93723f06236dc820636d9cc6e36c22b53369f127c362447b5361743573612ccab3605cedd35d92fb935d4876335c1415f355d2eb43534f1c4352b559b34cfb1a234cd0a3c34bd92e334b3636f3470f13a342ee58a33ebb7d433e5ce0d33d535213390e8573333849033049af532fe2e0d32fc7e7c32eafe2c32dec13332b9943032ad2da332aba165327f6116324cd03e3248f8a0323ceade32124cbd3206e4bc3202528031f52a0931ebf9b431da2ced31d370fb31b84599316f6ac931467e6f313ec350313b8def313597be312915eb30e4d5ad
  | 6, 7 => 0x40405d433fc8d22b3fc476753fb81de23f8599403f43c51c3f3471a93f2774f63f1c86963f082ffe3ef9e8c63ec522fb3e9ebe6f3e5e79083e3a6dfc3e2743bd3df477883dd719173dafe6353d6089e83d3209773d23ccb13d08f82f3d01d3cb3cb986ea3ca514453c97b1a23c5f4a453c43aa6f3be654c73bd98a393bd2c6a83bcedf133bc21c1a3b8cfc1d3b8702443b6c5d693b353bd23b30d4613af0e5d03abc37383a9b0a0b3a9a11563a89a1533a231f303a21730239feb07539fb5db839bddf0e39a777663980e84e393630d939064a1c38f62a6038e8e59838e746f338d9e54038c6fe4438aa9742387e2374384a469a383a77d1382e8b05382bf0e7
  | 6, 8 => 0x4ba0153e4b0331644afed89d4ac7e3654ac5524f4aae741c4aae5d264a6fa6274a55eed64a1c0ab049f37a7b499a6c0a496814764966fcc049355c6f48e46cb248b27bdd4853cb6548313c4548213b1747d0ab9d47c2412047973ee546f8474e46f0f5fe46db55a346d32f2046b5883a467a696046253970461eeabc45f7fc1c45ade490457a83134567eceb4550fb14451a7cea4518752444fd82e444d9dea844b2fa0c44907b3c448e9c834468f503444e3dc3443f3e91441ceac0440fb80943f50fd6438f4b5b435ff7ce43143ea742e842e4428d15ca426510d9424c63c74230547e4226a3c4414eb6414131d7db41302bad4103f7c240e9194140e0e81e
  | 6, 9 => 0x5719c61156ef620a56858fd356010aee55eb63f455e3f0b255b7ac0b55b1823655a092c855970e1f5506e31f54be876f5488f0e553f5ff4253d84dea5306af2e5302a9825214e8405203cf7e51c47d7c51bee76f51b244395196c5b6513668ea51264ce850f2336d50b556d94ffc86634ff7b9d84fde0d8b4fc134884fb7725c4faeb2bd4fad61a94fa43d494f8270bd4f4fe1314f02fe524f002c6e4ee4194c4ea8f3604e8899764e881d3e4e7dedf44e7d4c254e2c1ea74dd85f284dc98a5c4d7087394cd66cbb4ccbf8324cc9953f4cc6026d4cbc9d3b4c856c514c73adc54c5ee16d4c55f1934c52462c4c301f564bdf236a4bda912e4bcfdc944bc33eee
  | 6, 10 => 0x614002d56123cbe7611daac16108626f610732d460ffd1a360f7668260dc4fec60ab6dce60a1bfe55fe8e9df5fa55e315f9c602b5f7d6bd55f7c07d25f51d0275ec424a15e7bbd355e40591f5e1f1a8e5e04f39f5de6d6895da8fed75d78b3585d6aa6845d56a3d05d39c2045d0dad455d05edf25cf2a95d5cb6b38e5c95478d5c717f165c6278745c0d382b5bdd61fb5bcfb6185b9f461f5b680d2b5b62a2885b49d8815adaca6b5abd99c55ab50d465a1567d95a0b819059f5108b59e0b9a059aa387f599cb52359628bb75956b60158cda01a58c0334058bcfd2358a80bfb589e91c258645a9358287b67581b989857ec096e57e1921f5738c896572f7462
  | 6, 11 => 0x6b597fd36b3b91c56b2de2346b2822246aa8072e6a7ab7cf6a1490fb6a0d4c9969f9206a69f79ff269d4070c69ad4ed0698fb10a6951f911694684f46937153f6913c5ee68f24db168e9547f68da05d368938c7168242297680e947f680c1e0a67f4e96a67f00cd067bb5db4679c0436677f730e677ea6c867767d3d6713a8e76663b6cd6657489b6653b1a06628f7e565f5604065de5ea665c7f1e165c34b256549feac653d59ad651862cc64d7415364d7174b64cfacd264a1839e64937611648a8d97647ed022643ffd93641d25ff63ed0f9463cbb92963c81e34639bfd76637dd590634f199a6341b5bf633801c2631bf0d66276c5d6625a987b61f41b5e
  | 6, 12 => 0x76f53fc176f1123b76c1672176935c047685c3257620850d76066d94760633f375e576d975d7845575a15fbf759e1ba875812d247575c011755c77a174f893b774c305bb74645a4e745170c374297a2b73c2328573b0d8a773a501df7397e2387397d8a3738f91727382772d737f4d0173687264730c9ab272ef6dca728b0c5d7259cf0072489a28711cbb3471180687710e4d1d70c7a0b870c44dfb70b02e3b706869f57027e879701d61636fefd8bd6fe6d7376fc3a2a26fb1d5db6f46842d6f2d780a6f1ad6b56e8f62fd6e89a2ed6e74741c6e6707666de07b1d6cd61ab06cbb87f06cb379da6c8a31a26bdd803c6bd7698e6bade0a06ba591646b785db2
  | 6, 13 => 0x817f4afb8138538981191fb980fe47ff80ebe79580a8934580a2987a809d05178031bc2b801ada7a800f65b2800062247ffe4cb27ffabbf97fd9ddf77fc4bddc7fa44d337e8691c77e0587877e03f86c7dffcae67dea680a7dcc80047da07b197d9c6e8c7d9c1f637d9a4fe27d61f5f77d56143e7d2507ce7cf42f847cc623967c2cfebf7c1e2e7c7be36d2d7bcc9cb17b4845a57b3832d67b2e13387b101f467ae0a11d7ac203ee7a6f5a907a4b5ca87a276aef7a05d93079edb07c79b13327796887ab79345de278cb254c78b24dad7889a8af77f91bf077d6596377c8fa8d77c7273677b55a6f77b17c8377a7ff597760832577313aca7716bb7176fe9168
  | 6, 14 => 0x8ee932258e8da95f8e8cffc78e6f71098d8f1b4a8d7dfcb68d2a1b628c95ff338c809c4e8c7d62ab8c5fc62c8c3c2a9c8c12ba818bc342ba8ba553578b7e11088b605bbb8aeb8fb88ab495858aa38bcc8aa13e2d8a62581e8a44b6498a33cfe089191e2e88c5b79a88a9c96b88a0edde8892e05188470c34881ae44f878e82d6877198c08700d75586b305de868a24cb86567c458643348c860824c785b310c1859fa3f7856b869a84ea7f1c84e9c4d384acbde3845ab3cb8459466c8443793783dc1a3e83858d7e8348c157833bb76a82f225d882e8d69582e425b182ddbc4b82317ee98202a8f981dc786681d0bc9981b4f64f81b4b7bb819bf75f819a9741
  | 6, 15 => 0x9fdb38749fd30a6d9f991b2e9f8e79029f67cab99ee567cf9ec7d2649ec6662e9ea6c2f29e2dbe589df19a4d9ded1abc9d3aba089cc4a53f9c38d3f59b88dbb69b07e5669ae2c51d9aabf5ff9aa9a1fc9a302d739a15b96399e4e11999ad7718997c1eb6996d4da099506617993fb619992260f1990e3ea298da140e98bb05f798adf3bc989e750f979d0103975741c9974788b3973a34a597181c849669206d964f0adf963c0381962c4ba595ca51de95929fde94fd869194b1cd8f93f75b8093bb99a093a4b7de939ae951927cc259927b1180924c073991980231916e7eb4916609a1914dd61590c4e2e49048891e8fd4d9798f5be36d8f508dfb8f4176b6
  | 6, 16 => 0xb1a26e11b1258565b0d85930b092519eb03ee8f2b034b54eaf81c9c5ae4c15e2adc781abad291660ad021631acd99b96ac670bebac3eb054ac1710e2ab23472daae6e9b2aa93b566aa92cf4aaa8685c4aa79f4fcaa594a4daa3c941aaa2e95c8aa04db61a989727fa98398f3a97a21bea97210d1a8d9543fa7dc414da7d12ba3a7aaf37ca76b4f4da7563b64a732349da6e208f6a6cd14ffa6aa4a46a683fe8fa605ac9ba5fde330a5b28296a5564fb6a47d430ba46b4488a409ce84a3aa8a42a31d40b1a31b678da2792c8ca26b1effa257e7d9a230c42aa1e865ada1892180a185d9f4a1213679a11bc242a0f0b55fa0bc2fc3a09c3ad1a06470daa00507bb
  | 6, 17 => 0xc373378cc357c38fc3418f30c315fde2c28149eac2289c0ac203810ac1fa7d18c1b47ffbc176fd74c1478218c0ced793c0c85055c0986a46c0670c18bff642c6bfc4f40fbfbf4b9abfb47d19bf124768be934390be1fb40bbe157cabbd88520bbd3e299abcc96a90bcb10189bc621d01bc4fe7f5bc48e93ebbf17ca5ba21cf0bba04a7adb9cee9f8b99f5d12b91a75eeb8eac0d8b8a2977fb878f4cbb7c5596ab7c2d41db6a518b1b69c1830b6799960b66d692fb63d8776b634992eb5bd62feb5b90ca3b574b6a1b5400809b4cce8afb4c9c685b4c8bb29b47f3681b3edf811b334208fb312af53b2b5ed1fb26683d0b2632cdab233544cb1d051abb1a27f24
  | 6, 18 => 0xda8034b1da7e1448da075c22d9a47bd8d985b653d97616d3d810d737d7d91963d5ace93ed5954b53d5890b0cd51a3e9fd44b61fad42ae881d4007c08d3f250b1d3443281d3315ec6d3225edfd2ffdc7fd28473d6d2834135d223065dd1b8bdd6d1932a44d14c0bc3cf7cbe37cf54d149ce5c1ebbce2e0008ce20320ccdb1f210cc6c4172cc4a718dcc22a61bcba7bbdbcb860645cb7a0fdfcb74888acb4022ebca8ca0f2ca85d20cca02f4c2c9f06c15c9b8048fc85f8551c8245490c7dac199c7ada8d2c7a0ca2fc777e09fc7581aaac74d6610c6a33805c68c9066c6456ce1c57f7ab5c4c111bbc4aa987cc4774d9ac446ecf9c3ee884bc3ebe547c3dd384b
  | 6, 19 => 0xf825fafcf7a692e6f7560a7bf6c269c6f5eb78c7f59a7d0bf5851674f524d58ef49a600bf4993ad4f4274364f3ff75e0f311d981f1de0d09ef2e6223ee21ea0eee12c54dee017f8ced6a90c8ed0f080debe74499ea6b86f1ea5557d8e9153832e86b5e54e80808dae8063eb6e7796d93e6f5e72ee6c4baebe6b6a718e67b3c6fe65dcb42e657fb50e5d07740e588473ae5519088e54a1276e542f83be50d3a86e4cdf75ee458c67ce3d70c28e37d30e8e356cc4ce2a57a7be26d1475e1f00fbfe1ce3c1de1bb3df2e0b33483df841550df4942a5de95f45ade73e3bfddce5438dcea2b18dca52eaedca18347dc9eff1adc28f74adc1ad599dae0771bdaac8547
  | 6, 20 => 0xffc3fb72ff4ea662ff240698ff0316fafe702700fe06ba99fd3b5006fa3e4babfa20922cf9deee25f9bd7ce9f8d39dba
  | 7, 0 => 0x52d9e0f0527ddff05197825050f8f19050cdc2205079cff04fa6d9d04f5e95404d7a427049fa28c04715e16044904a9043d33b90431f9f9042c2dc104186bdd040897420405c08203fcd6e203f5a31803dc30aa03b1e82a039588ff0371beab0359d336035871b4034aa84a034763950342ee7a0312e37b02c7e1c602adda4e0263fddc025a493c02463e47023e56a50235fea30235e7010229a829021a30de0207ae4701e3068e01be086c019f51af018c5de90188bf72017af30c0178238301766d81016d7b82015f4010015055d40146f41c01387c5e0118105d00e24e8900bd3d0b00bcc88900a8eff1009978f50024240800193d7b0010041b000c4031
  | 7, 1 => 0x945fced093db68009313f1d090ca4c6090b2c3008cdc9ff08cb9ce108c04d1d089ef0bf089d45b6088b9c370883b66b087d4564086df8bb08555ed8084c4a9c08485be9083a96f1083591010830b99c082d6e13082cefe80812e9d207fe25ca07dd4fa807d5316f07cb813407b2b3c607983db607609fd4074e33b2073325e0072330e4071ebcc606d33f7406d1977a06d133fa06a947f106a471e50674bcee065b88aa065b03040657a9610644efc80620bd3c061ec7a90613f48205ee8e6e05dba0bf05c0e5f605b2eac505ab6a7705aa94bf05a8bf0c05a6943005a02dba0583d1110573298d056af0ba0560aa7205507aef054815c9053be41f0531dfde
  | 7, 2 => 0xd186e1f0d16ec7b0d152e4a0cfdf2310cf96de80cd48c5c0c95bf850c7d955a0c7515ce0c5be1980c4eb6810c4cdfcd0c3025590c2d1daa0c2225300c1b94cd0c0ce0890c00a7250c00178c0bfab2b30bf806d30bf1fbec0bd79f820bd38b9f0bae5b370bab8a350ba8a9e60b9ee2060b8dbacc0b70e1e80b32932f0b2284d00b19df0c0b1419d90b0ab8450b05ba070af1588d0ae4e73e0ad1e5480accf95f0ab15ee20aa4f3ca0a9cd3050a78bdf90a6f06c80a61674a0a561c400a5222730a4e56090a3a77c00a396b950a38ebc80a3643350a35091a0a2632930a200d4a0a1c88f40a02080a09f0a3aa09d41c9d09baeccb09b82683097f4255094a91aa
  | 7, 3 => 0x124896381231c29f122fef111229b727122391de1218d9d311b98cfd1194d57e1194261f11932b791182c6e91105c7e310fdcf4610eed49110c7913810bfb41810b01479108dfb00108beb8e10873aff10857f001082e40b107eac711044947410397e05103915950fe3bfab0fcf05c80fcc143d0fb172a50fad36060fa1b6220f9f8c4e0f9362740f88b3880f66eb650f5e8c8c0f52f7e70f4449ac0f3c26be0f27162b0f250b2c0ef2837c0eeac9300ed51c0e0ecd7e060eabbbcd0e68bc0a0e61175a0e5684bd0e41de8b0dfa82c30de5c5b50de050250dde4b6f0dc46a8a0daeef0b0d91965d0d8f4d4d0d7fcf030d6a41550d4c96070d4b6ee40d1a2027
  | 7, 4 => 0x1882c7a11880e9fc186b8f5c181b6ec817ebe64817e17fa417e0543f178afc101783d36c17803e9d1778598a17744cf81769b9701747ce40172867e71702826616b0e23816b0be7416a7a1ad16a0d74d168962f11682538b167ebc1d1635ced6162a3649161dea57161ad83315ebf2fa15e3d4b915d9e63015c5698315bf0bfb159e41e5159dc5ad1585bdc915626a9515613a26155737d0154ef378150c589714e8b4e814bee2c514bd3f9514b04b7d14942a37148e2ca0147387c814572b6314529040142726ca13deb8c61383ce791370e806135a76ff1357233a1345c7c5133bd6551332ca01131d3b54130e3cd912f5bc5712f1e78d12d09da312b7be21
  | 7, 5 => 0x1de93ccb1de8a87b1de210981dd645d51dca328c1d815c911d78db171d6dc7ad1d64beba1ce29ce51cb221c91ca1fc5c1c9476741c90119b1c824ef81c76d1741c6ef0421c6686f61c54452b1c1695531c0377111bf318101be4486a1bbb453c1bb8628c1ba123781b9e85b81b8240731b5aa7ce1b55c5ef1b5236211b50f3c41b3609e11b0cee2b1af56c211ae554351adb9ef91ac4e12f1a9b0e7a1a957bb91a812e9f1a5d2a9c1a1c165b1a0a201f1a0397ba19d6e25419d36066198257a31981400219729319196c97d4196939d21961052319587814195708111929eff6191c88071904587318f5929718f4e10a18b26e2218ac6e2518917f9418889a7a
  | 7, 6 => 0x23763cf22371f15e23602ca32343ced9234095ff22f2103122eebb1f22edaba222e4e37422e36ade22d3c4e022b12ef022b0f35f22a39c5a2297107622670883223ec96b22340de7222383cc220099e721fcd0dd21ea349621da66e8219fa3b5217de21421701c682164fee0214525f5213b82992118d8ca2112506520fb4f1320cb0c8a20b6d828208cb324205af32a2059c65c204cfb9c202b40b22016bee31fe9942c1fcef5c61fce16b31fb6b1241fb5a0c21facd7a31f9138c41f78d0de1f7674491f3e23d61eec194c1ec8cee61ebc945e1eb180c41ea89fbe1e85d81f1e73f7591e6e6ef41e68ac181e2227861dfb45261df5c4f81df53d721df4cffb
  | 7, 7 => 0x2990012d2989f1ec294cfc6729450b27293c0fd5293af78029314a1e292d555f2920d6ee290c466228d0eb4928a5bcb42898a3ce2885da4d28443fae282ec36b282e0aca281e7a94281cdb4328172b8d2807443f27e89eff27d6d48b27c93ad127a704062791efa1271aa6fe26c8b5c626c74c0626b85e4826ada6e026931444268316fa267ee6c0267168262652ef7a2608b5c725fd7cc625fb5ca025eb7b9e25d1910e25cd4ba525b758692597e269257d279f25492096252c37e225029ba324fe889724bc32c924a4de90246a0b8a245dbecd2430e17324216c9924073ecf2405f5cc23efb98523e95a4623e1233a23da46b823b7752d23b0b50723a4806d
  | 7, 8 => 0x302c87ea302a0ae3300d73082fc1b40a2fb224de2fa0d4092f6ca9782f6b818d2f3aa9432f2d333f2f244e602f15f2d72efd426c2ed106232e93e9c62e80ed852e79a6882e73ac012e5969022e46958b2e1f778a2e1d68462e19b6e22dfd8d012df7aa6c2ddbe4da2dba570b2d9bba682d930dd02d7eac952d4ca52a2d48cd4d2d0b08af2d05800a2cc6b4a22cbfb75d2cbb319d2c9d909e2c73af412c6de4ae2c0d41422bdc242a2bd342aa2b7e36a02b77caf02b6d142c2b641f9a2b411ce62b3bdd772b3290202b15f77a2aff1c0f2ad101ba2ac5b9242abf74ef2aa75ad22a71ab6e2a5af2ea2a20277c2a1cd32229ebfa5729d523c129cb7a7329a5830d
  | 7, 9 => 0x358231293576bc213574f688353b912135389f97352ef4383502d30835017f8434ea9d8534d0c55034c3851934bd92e334b3dda734824e4b345c489934321a27342f549534173658340559ee33f8bf9833e1110033ae2858338c9ad2338b1457338929b9337ed9b5336938d933598140333fecef3326806b331102a833102a5c32d4864e32c2068732ac8e813292c57c328aacd0326f2842326889ca322057b63214bfa631f3ad7631bdaf9d31b52cbf318e383a315dcac2315708a131558eeb3119d4913117d85f311656bb30fab30230f1220030a17b26309c69a1308f3f3f308a8d7e307c5741305bb512304e4479304cf6a4304a722b303a2c18302f8f99
  | 7, 10 => 0x3c7bdb083c3317553c30dda73c0964e83c05e1c63bfbc27a3bf742e43bd23dc43b9f59253b8ce1873b5dde5d3b5809fb3b4b9e023b22fa393af510bc3aefc9ab3add98ba3aa0418d3a9cdd1a3a9480853a906e1c3a8e31643a8927f03a78ead73a724be13a2919be3a1fbb5339f5ae2a39bb472c399d2fed3952aa08393a51e6391f6c3e38f9f1d038f97f9d38de45a83899b8e13893beba3889bf7238879a073873d4223872f208382e8b05382d8f773805db1037ad3d8f3799ffed378dad9c378a07dd375cfd24374cd303374701c637223166370d950e3705812c36fc687836f5923536c90eb0365d7096364efb093622fc1e361a581035ac22d835907712
  | 7, 11 => 0x43db200343d0d33c43b78a8843a1de0c4394feba437f917b4357527d43546aa643512912434f2296430988cc42fd434042f9159c42e4851042e11d4e42dd4d4942a5c7fd42a4684d429e50b9423d3c4e423b0fde41eec1fc41be98b9411f0c834116e99540fbfef940d524be40a1669c409f8ab4403aa2ec401ca1623fc6f07c3fc476753fc308d13faa646c3f81ca303f73c4e33f5076ed3f45042c3e94301c3e611e2d3e3f28e83e362a513e1439d73e0ae8303e098a5f3ded95d93de6cc3b3dd895033dc8296e3dbce0d53dbc044b3da22b0c3d891e0e3d71fd593d3209773d1f58a03d1bf2473d03c2b33d02ddb43cf4fcd73ced2cc43c83a7e03c7eb0e9
  | 7, 12 => 0x49a68b81499dbb88496c5f8d492291174910e1cf4909972048f220d548eaf00048b115d748acad09489e7dbe4887d5014879a973486b9cc54852601f4830af334828eedb4822f1194819470e47ef597b47dc3ca447c2ddf3478cd288478a6e5d476e0a9b4740003f473a9da3473a6d924710646846f8474e46d95771469d19a0465ec4094646e00c463f6b22460863bc4605170145eb319d45dd1c1545da715345d5b36a45c9387e45bd00e645b2546a4599525b4591ff1b458ce2634553c501452dec824519a0db4516992c450bc69044d8eb5a44c69a6744bf6ebc44ad38f3448e9c834489c9a34477af8f44656a0c4458557d44333198441082d643f8662a
  | 7, 13 => 0x4fbc89ff4fb750c94f968dac4f8a52cf4f84e4414f83d5dd4f68bd364f0a1a614f09552f4ebdb7684eb451ef4eaa869d4e9f63764e87412f4e8393474e6f394b4e47f1844e2926384e1ca4aa4e162c9e4e10be834e1068694e089b954deb64974d5d034a4d5415874d4c66a74d19e5974d0e53624cf01bbb4cefaf374cc3be474cc0f5cc4cc021bd4cacc4fc4ca0b7c64c87034d4c76a3c74c69cffe4c3ee3be4c2e2dab4c1de4d44bff6d424bce73ae4b5abdb94b5a26174b59e9114b550f714b50da444b17c2144b0721694aee95694ad286cc4aacdde34a9c663a4a97a0934a8e4a264a07ce474a058ddf4a04c69849ffafd249ec05f449cc1a8349b03c2b
  | 7, 14 => 0x56dc016156d73f1f56cd3b8556ac910056a8a9fb563e300a563881a455fdc57d55eaa36555dd894c558b77de557f665755784b9c556115e6555672e15543a0675539a68b5529dc49551ac63854d197f454cd2663549473ae5478803b545cd2795431b23f542a9fec540efd8e538a35da5385715653756e9b536d4d26535d66b75359b3fb53561912532862f053272c7c531f29fd5302a982529b3704528cf0845288c9f25285773552751fef524b30b652267abf52131f6c52084b2c52083abf520603895205fd8a51fb152a51df0e1951db4f1a51ccfdab51bb968e518fdc6150f4e59f50d632f750c6031e50b5442c508168075047705c4fe884164fcdfcf2
  | 7, 15 => 0x5e2b0c335e278f0e5dfc82eb5da496675d473a4f5d2b433d5d0c7e285cd503df5cc5a5c95cb715065cae777a5c8c99095c8704475c8048ac5c4850ef5bf745775bb9c0fe5b9aaa725b996a2d5b96d7675b6d297d5b26af105aef23a75aedd26d5aca5d735a7eec075a79a54a5a6f97535a6ea6af5a5f46385a4eb54a5a3cffa55a0fd8f95a06035559f1917d59c808ea59c4b28559a1e079599cb5235916f36a5910cd9858fc5c9c58eb419658e3a88858d6963f58cc699658c7185158c2ef5958bd7e3858bcfd2358adaaa058ab8d105874c9ef58305ca058039e4a57c5e87c57a6a01357a0789d57921b405791de2757378c3857106ce856f73cc156f51c36
  | 7, 16 => 0x66531f0b664606fd6625159d662141df6615bc4865f6238265e93dc065dd7ad365c7f1e1655c4e5a654483886539ae46652273bc64a612bc645e3d0063ea40ce63d45e7463d1eb7063b72ebb635ccb64634e7c64632a33a46305ed4162d8cb5d62bc2e5c62b0a6076296db27628562b1627d29de62670b9e62626a1b6245d47962407623623677e9623567bb622d0e09620a527061f7222a61eea8e661e76f2761ac3cee61959ca061546abb612e0d7f61183eed6107f61660d6c19560c081b7609ba3ab6088d7de608375a0607ce25b603fd012601b56c6601407686001d5a75fefbc7d5fe54eea5f83829a5f3dfddc5f165cf25f04a3105f00935f5e7132cc
  | 7, 17 => 0x6dcf6dbf6dcb66586dc7a70a6da936f06d939a626d72199c6d6cbf2a6d1b550a6cfdbd106cca8c826ca5bfe46c873f416c6b07056c383a706bb879b16bb38dc86bad69396b9ca6a46b504f2a6ada373b6ad93c0c6ac5e7666ac4e77d6aab1d2a6aa680f36a6c21046a625cde6a5e2e496a55e1356a41b0736a4084236a38ec4f6a161b426a0ced6c6a01125f69cae70769c1909169b46fdc69548d246944a1726937bffb692befcd691e0169689eda7668832f4968621d3f68377a7467f8c41b67c3a34567a1484c679a9a756793ee466780426e6773c1ad676e5419672e59816724a5556722c01366f87fdc66dcb78966c18c79668b46c36678e4496653a3d9
  | 7, 18 => 0x73ff5c9c73f750a373e7ee5673e5a4f873b7125c73b59d93739446207367d91673609e997357c994734c9f7673372e18732cb9517322a3cc72f0dfcd72bc21e472a64171729b2e0772929234728009267274b948723ff342723fb1a17224cbf971faf6d871faf0d171ece1b871ebea7c71da6b0e71d3a02871b8b9ee71afb55271a437ce717d774a717115897118068770e8ab9670cbec1270837b6f7060cb4f7050cc06704a6590703431b170065eca6ffedde16ff0d9016feefcae6fc2e2136fa9bfe86f987e2f6f6efb416f508a4a6f4a1e5d6f2eb18f6eec8df16ebac4046e9007ec6e8f62fd6e89a2ed6e7408676e5e720a6e5a34d56e25ed676de2735a
  | 7, 19 => 0x7dc7732a7db3707d7d88ebb87d6f894a7d4a419d7d22d1117cb55eb97ca098227c14ddb87be2911e7bac4d1a7bab75987adeaeee7adce7bd7abd3eca7a715ace7a6b9abe7a465f9c7a45e6c379fd2fbd79ef6f1079e743ee79e27bb279bc3e827928a43078fb876978d8d13c78c8bc00789e7b0c789be7d6789571ab788c2ff5786dfc59785ddb12781d55f177f91bf477b45ddb777d3156774c34fe7732362376f1123b76d0c1e376ccbe8c768b955476883f0f765f42f57647eb1276332793760633f37603a2dd75e8794b759e1ba8758859847582c1127571a8db755c77a17537454074e4177e74dd2a1a74a02d8f7480d2477438a39874197fa67413256c
  | 7, 20 => 0x84e0f7e784c9baf48453f5e784366cf784013fe784013d9683f3c8c783db047683b377ea83965965838cae8a8369a809834bdbd4832e75768315c73282d30a0c82b0af5c829f101482771924825c2ade823c15fd8232e66481e0a191819b4b08817986fa816d22cc8167be3481551847814c09da8128f3f3810ac0a180fd971480f5fc9980df4c1680c69aef80c6784c80c5100980b4f63780a2987a806943d1805199b4802b755c801aad267fca39d47f8e9d3a7f8349fe7f7faf457f6c93bd7f5292427f483f8b7f348d087eeda02d7eed37017ed849657ec9c7b37eb9b15f7e76f86c7e5eb0787e3030dd7e0700227dffcae67de5e2f37ddb6c327dcc8004
  | 7, 21 => 0x8c56c8a88c47312b8c3afb688c2a30e88c2048b48c120b358c10cb318be58ad68bd8ba188bac2b128babd6758b8ad6f08b61a7168b5806898addff2e8aa3ab568a22a43e8a224c2889fb74e689dea0d689d7460b89bf6807896ae38989634f318952d7948917649e88ef6b0288d1ff9888b87acb888b0dc6888486d188808b15887b09918869664f885da74088013b6787cdfc7f87b698fb87a82a1f878a6a05877e346f874a584a8738119c86bddedc86a3fbbf869ca7628669f43a86453eb9864345b386412037862c97c68618a37a85dd836685c93bbf85b1d8b38594be758577d8858574e5528569583985646c2b853476d2851ef2528515b8cd850bebc3
  | 7, 22 => 0x955a7cc095546bd0954a07bc952b22c5950f3526949a118394726a869456a4ff941f7fc49401b7b193d89f2993d56e6b93a98caf937ec4bf934ff48a93384e8a92f9ae4292b1846c923619c091ecb7d991c011c191b813ea91b3d82e916748739144f6149132cadd9061903f9033b524902107ba8fdfe3ad8fb464b68facd3798fa4fb548f7b5de48f6f7fe28f577a9f8f5565b78ee740ff8ed8dd848ed298248ec7b0ec8ec351418eb6e2ca8eb577b18ead3fb68e6f71098e61c71e8e5910f58e46ca478e3d634f8e29d7d78e26e5f78dff31bb8dc02d048d95a0e98d915f9c8d8425078d47ec548cfb942e8ce2148e8ccad26d8cc9e67e8cbb13f68c8e4dfc
  | 7, 23 => 0x9ea6c2f29e99c5e79e8fb9389e722ac39e4ff7719e45c9dc9e36b0469e2dbe589e2963479e08b2919dd97e959dd249f19d8e14769d5377919d4e037f9d185a189cfcfcb29cee05e09caaf3c29ca75a479c6d66999c69df519c3461a49c2b33e99c27b13a9c0945a09c029e899ba8ca2e9b9703f59b5bb1f19b53791e9b0132a19ab8455a9a9d4eb79a8d7d6a9a799d4d9a4707359a24b0be9a030f40996dd3cc995be1e199487aa89944d26b9937be1a991ca95b98c6cc9598a4197098a20661989e750f985f075a9836ef2697ffd87497e3684197d1cea79781008d977147d69714711d96f04a0d96ae3f2d964d688c962c214795e626af95cf62b695af214b
  | 7, 24 => 0xa927f774a8d0e661a83a05cca7c8dcf2a76b4f4da7432f58a7352dc1a73369e3a72e4336a6ea9da8a6b0199ca699bdbfa683dfdba67b0d35a6768364a65b951ea640a41ca6268d0ea6081633a54da927a54b1580a50c7df5a4f94880a4e7b630a4e72ef8a4c25faea4b7b929a4b1ae6aa496e4bba4414996a440ff2ba427599ba3b74bbea3b4a789a3aa8a42a39c9fa5a37f1985a375a935a33be304a333f748a2a0d34ba26f432ea266a05ea24ca910a241a4fda23d3a6aa235e5eea2066a62a1c22db6a18ed7a9a18855f8a14a76b7a1197445a0f982e0a0ba2447a0b0d0eba0a58af5a06a0ba9a04acc1e9fcd5d299fbed9729f67cab99f31eb719eb1c3c1
  | 7, 25 => 0xb1838f47b177d426b16a3610b1514e89b0f356e2b0c888bbb0c810ccb09a7092b05f3adcb03b1c5fafbe655daf81c9c5af552038af2cc0a1aee9412baedd696eaeaebacbae7c8ff5ae7a07f8ae448bcfae40f7faae28aeb7ae0c6870adf95653adbb5be8ad7136f2ad4fc582ad3be70cad0bd023ad09eef0acfdeca1acf6fa26acd99b96acd6670dacbf819aacbdc9beac9defa9ac670bebac3c988dac1de386ac0816faabf9e0bdabd61055ab7b52adab4af440ab49c28aab377bdcaad037f1aab955c8aaae7d83aa82d705aa7cb906aa6c74bbaa66f2ccaa61b361a9e57dcaa9c2e99ca9925c3da9851227a98165a6a9801ee4a9744f92a9622045a930a090
  | 7, 26 => 0xbc5e719abc1d1430bbf9644abbdea910bb9f5d81bb9a2adebb806acdbb742655bb6094a6bb48fbf1bb151e4fbb047345bafab8a0ba606b29ba35e8acb9947db6b96455b7b9125b9ab8f3b578b8cf998fb8b4c543b88ec8b7b81e088ab80431b8b7f96484b7c5596ab7beecdcb7bed18eb7a8f6efb7401fceb737b8cab714a43db709617db6a9ab77b675ad37b66d152eb657f013b645a547b63f02efb6108d99b5e1844eb558942eb556e661b4c8bb29b4734b87b46a988ab46067c3b4576ebcb451dbfbb44ea222b4122ae2b3ef1ffcb3aebd22b358c21eb34d471eb334208fb312af53b2d0bf70b29c2d66b2634747b2466a4cb23ccd8fb1a60c98b18896bb
  | 7, 27 => 0xc91fbe5dc9026870c8f8b2c0c8c9026fc8bad4eec88bdcdec88b6f27c7e93d08c796669ac76aca4fc7581aaac746e14dc72a8082c726ded1c722c4afc7147b79c6e637d6c6d9a3e1c69e7be3c65854a2c6456ce1c62a8d91c5c197f6c5b0e1c9c51c6308c50fba8ac4f17c22c4e571b1c48380a3c46e9559c46975e9c44c184fc3e97801c3e22da4c3c77ab0c3c143e6c38bd864c35d868cc33155b1c319e2a8c2a44bffc23c5316c1d9b175c0a7fd53c088584ac033d3ccc0218d1ec005c2cebfe054e1bfb0bb14bf8fc338bf729952bed1f422becd8a39bea2b086be769f18be29aebcbd82f315bd575833bd1857eabd16353ebd012136bccc3fbdbcc3dd08
  | 7, 28 => 0xd94804e8d92ea3f0d8f56457d8df48fdd851463bd83e9696d825c4b2d81b66f3d809fbf4d7c698f7d7ab4eafd7899138d65829b5d636b048d5aa7164d5a576d8d5920e95d57f7a4cd5791cf1d558a97bd51a3e9fd4d302bbd4a7688bd475a5e5d466f399d441c802d438ecc3d430d163d3eac63ed35e178cd35d4250d32f5de1d2b65212d21a4e1cd1f4f67fd1d61c66d1bac628d17225bbd1566dadd10ff778d06a7c0fcf5eaabbcef7f5b3cee27a34ceccc617ce8dcdf0ce361821cd838d05cd58f545cd330f57cd197cd1cc4e89a5cbc9bfe8cb7d4e04cb7a0fdfcb488ab3cb349801caea07e8cac188fccaac0d7dcaa18f6cca0622f2c9f3d846c9d34933
  | 7, 29 => 0xe4844c2be458c67ce414a759e3cc8b76e3b83e5ce398d376e38d55f2e37f5dabe3764d97e36c5287e355c158e30df211e3032fa0e2d0f16ee2a82170e287ab1be27ebb7ee2435519e1f74cd8e1e47322e1d5d790e1abb9bde172e9bce0fc3670e0addcd6e05ce993e054cacfe034b207e02ae3ace00d90b2dfd4192adfd228b2df99d6a4df961ebfdf4942a5df26c378ded551a2de9849e3de97d81dde91cd35de786353de41b497ddff65f2dde2c402dd09945fdd076004dccf3521dca985b1dc8e32f7dc7a461adc28f74adbff3966dbaaaeb5dba0175fdb61de09db5dd203db3dab48dae3d806da803c01da61dd2cda40191ed9b59298d9a39fc9d953872b
  | 7, 30 => 0xf4d2a7daf4a423e9f41c0488f3e6b4a2f3e3cb0df3a1c7bcf376a56cf34b22e2f280ddebf20fcb3bf2091ed0f1fe0360f1da7bf0f1630055f1594b19f1338859f0ba83bff0b61a27f0a84d10f05d4a1befd46819efae6c75ef7db586ef57b8faef3f8a25ef335fc1eecaffd0ee12c54dee091011ee0895d9edd69c6fed62bae4ed41d198ed2d3eceed25ffc0ed0fd5f4eccded26ebfd1c1ceb9651bfeb9304d6eb69f210eabfde29eaa78c21ea00f266e985868ae9060583e8bab8e2e89b9af7e894ba39e85a7ff3e807bb1ee7deeac6e6a4d76ae6936f92e67c845ee6711f6ae5c34f03e58b88eee542f83be50d3a86e50cd6afe4f4edf7e4c24696e4a90531
  | 7, 31 => 0xfffd9e4bffda8dd9ff1f3eceff0316fafea4321afea2a718fe6faf54fdeaed64fda51dacfd90ee05fd470fcefd44f826fcbedbcdfc4e4806fbf38323fbec75b6fb9c1d90fb5cedf7fb50f6a5fb43e5fafb2abd33fa9321d7fa6aefcff91c22e6f8d39dbaf871b900f7c43d1bf760f6a9f6f4507cf66671a5f5967a7c
  | 8, 0 => 0x161ad83314c25be7147be17a147387c814445611141f8fdd140ddc3213b478a2131d3b5412d88d1712b53745126ac74e122bc8a911c9fc5911b6e00f111d5c611106cdc710dfc44d10af5719108cbea2108a262d0f8db40e0f52f7e70f1c517e0ecd7e060e9187990de1f81f0db3a33c0d4c5b2b0d359d660d2e3d660d2c2e290cd4669f0cc838990cc27f900bedd9ed0b5d6d290b15b6280af1fed60a9f6c030a4a180909efeca509d69a7109703723093db6800907828d07f0d0240769545206d33f7406940e5505a02dba04be9b5d046cf47e0451cc9a03e5727602fbbdeb02c7e1c6020fff7e01dd076b01c0cf2f0185e19d01737d8800f26ece009cec3f
  | 8, 1 => 0x2fcf65772f21b87a2f1583e82dbb214e2d2b64b72c9d909e2c8c60822c8995d12c4612372b3beed92b384c952ad2a9b42a5066c529ac83962900b4f728a5bcb427e4956727c93ad127928aca2781934226c74c06268e2ccc259565192547379b25029ba324f1d90e24c639ab24ba3ed6249d63ef241a19e723b78f4822b3913a21f40ce01f28e87e1eb180c41dbf2e791db36f6a1da0f8bb1d3ebfa81d291e511d0c61251c7f660e1c3bd1d81c1a73291c1160c61c02e4e51b9b06e31ae554351a51558f19959b0d196939d219570811194eea6e1917953718ed5c08186b8f5c180f157b17c02815179ba568178028051742223f16ed244d167ebc1d167506e1
  | 8, 2 => 0x4cd3f7294c8d80f44b8b4c2a4b550f714b0d46544a93910d49dfd61948bfad1f479295b94716cec646d95771469d1ebe461f18e845c571634433319843cb072843a4cbbe436b49e542de074342a809fe41e4c45340fd5c8940f62fdf409f8ab4408d44063fc0243e3f521ef63eca17bc3d9f9c853d41059b3ce83b323ce7d84a3c8ae61d3c79d3023c05e1c63bcc4b8e3bb15d483b5dde5d3a9cdd1a3a4a87f93a2919be3889bf72375c328c36fa74a836de1e2235db23933578c84e352ef438352b3a5934bd92e333c0c900339b920633549545333c76583265f79931c32ec331b30d7c315f0dca30ecf62730c2219f30797d6f3069bd2d304644a530452eee
  | 8, 3 => 0x6e3ca8b56da70e656d7b8cdc6d42739e6bf2d3266be3cd786bd02c766b3d020a6afb3f026ad542766a48894c6a314b076a0e5a806986998d6952e2d9690b8184685bd80f67360e8c67108e52655e0be1655be55d64bb1a686438425e63d8096f63ce02366271ccbe611f665760f5b64260c081b76091d258608a602b603fd0126001d5a75f938c875ebd6c475e4f53365e4e7aea5e471a635bf8a09c5b8b47325b1760205a9a33625a0f56b159bf3e1358bcfd2358871ddb56a6587655fdc57d55da7180555e780a5514da2a53fb90b353e9ff7853cecfb753ad13b653256908526f455b51bfab7251a2f1b55111b38450d632f74d2e4be94d2885244cfebf19
  | 8, 4 => 0x923c7675917f8e9791505196911bcb6190dec3a28ed4acb68e6f71098e3118c78d8425078c6c5e0d8c0b847c8ac1d3288969c355895dd9a188c8f860881c49d686ac8c48868841c185a3bc0f859d96c684fccbd18402ce3784013fe783b8206d83b31a7d83490ab0824f20f681a2fbbd816c4ed8813e6f728128f3f38124f5e7810644fc8077f71980067e947e67abc27dc3c7c37db3707d7c3a52057b9abeb87ab727867a5bb7ea7a076bf279fc07f67985c097795af5387937382478e4f5a277cbd18276cf8eee76b73a477651891876374ac77584e27373f742fa73e927a173a4843a73793d2471e3fb21711403f870227bd66f36b6b86ef5db166ea16f05
  | 8, 5 => 0xb806c79fb7f96484b7794bf6b6c9277eb6c414e4b6b375dab40748eeb25ec8e9b1838f47b0b62913b03b1c5fb0316723af8e44b8af7aafbbad7136f2acd99b96ab2fae5aaaea7c7eaab832bfa99d0106a8fc3611a8aceb64a888922ba7787976a6ea9da8a5c5513da558841ea54e664ba451de4ea4234630a3d3d878a3bd12ada3ac4ce7a38fee89a05927dda039bc459e60f45a9ddb52d89dd97e959cf9c3bc9cee05e09ce2885c9c6b500d9bed4a379bce994c9bca85189b4c7f429b0132a19a7af97c99661cd898eb512997e4107297de4ccf97a2ad88979476b89790a9e09613053595feb81b95546bd094ffe11f9492ddb29406f9df93080b4c928a0576
  | 8, 6 => 0xfabb6945f98cef47f7601a9af6a010b9f5b49804f3c7c4c5f183bd6ff0ef3257f05ab396eeb98278ee18b783ee12c54debe13684eb406b8fe5563db7e3412cc1e27df1c3e183f5d5dc95c869d71460e3d51a3e9fd43a869fd3f12e28d304bc80d271ba71d2598addd118e234d0ab1f49cff609b7cf7791e2cef2f817cedaf033cddc3d11ca5896e9c9d81675c88323f1c87c4895c82a4e78c7fd48dcc7abb727c66da089c66c1ee5c6457565c634e73dc58557c3c3753fb4c3101f35c2d474bfc242cba7c088584abfb0bb14bf75efa6be871248be769f18bd880469bd4946fdbc41653bbc1d1430ba7a062eba11faf3b9fc0058b9a45e1db9653685b9046fc8
  | 8, 7 => 0xfffdfc59ffb3f673ff0a3806fdf4a2a0fc4e4806
  | 9, 0 => 0xee12c54deab44034e92497e1d43a869fc708d5a6c68acfd0bc1d1430ba47a138b749d50ab40748eeb03b1c5fa423463077cbd18269904ec95d017f5146d957713ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e01957081117a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafa0000fafa0000f000f000f000f000cccccccc88888888ffffffff00000000fffa0000fffa0000ffff0000ffff0000fffafffa00000000fcccfcccf888f888
  | 0, 1 => 0xff00ff0000ff00fff0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa0000ffff0000fffffffafffafffafffaffaa0000ffaa0000fcccfcccfcccfccc
  | 0, 2 => 0x3333333333333333ffccffccffccffccfaaafaaafaaafaaa0303030303030303ff00ff00ff00ff0055555555555555550000ffffffff0000f0f0f000f000f000
  | 0, 3 => 0xcccccccccccc0000ffff0000f0f00000fafaf0f0aaaa0000ffaaffaaffaaffaafafafafafafafafa0333033303330333ffff00000000ffffff00ff00ff000000
  | 0, 4 => 0xfffff0f000000000f0f00000f0f00000ccccccccccccc0c0ffffffcc00000000ff000000ff000000aaaa0000aaaa0000ffff000000000000f0f0f0f0f0f00000
  | 0, 5 => 0xf0f0f0f0f0f0f0ff0f00f0ff0f00f0fffffcccc00000000ff00ff00f000f00000ff00ff00ff00ffff00fa00ff00aa00fafa0000aaaa0000f0f0f0f00f0f0f0f
  | 0, 6 => 0xff00ff0000000000f0f0f0f0f0f0fffff00ff00ff00ff00fff00f000ff00f000aaaaa0a0aaaaa0a0f00ff000f00ff000fcccfccca888a88800000000ffffffff
  | 0, 7 => 0x5ffff0005ffffff00f000f000f000fcfcfcfcfcfcfcfc0555055505550555fffffcfc00000000fff00000fff00000f003f003f003f003ffff0000ff000000
  | 0, 8 => 0xfac8fac8fac8fac8fffa0000aaaa0000ffaaff00aaaa0000f0f0f0f0f000f000ff00fc00ff00fc00f0f0f000f0f0f000aaaaafafaaaaafaf0000ffffffffffff
  | 0, 9 => 0xffccffccfcccfcccffaaffaafaaafaaafafafafafaaafaaaff00ff0fff00ff0fffccffcc00000000faaa0000faaa0000fff0fff0fff0fff0aaaaaaaaaaaa0000
  | 0, 10 => 0xff00ff00ffffffffffffffffff0000fffff000f000f000cccccccccccccc00f0f0f0c0f0f0f0c0ff0000ffff0000fffffafffaaaaaaaaa0055005500550055
  | 0, 11 => 0xfffefffeaaaaaaaaffffffffaaaaaaaaf00ff00ff000f000f0f0f0f0f0fff0fff005f005f005f005ffffff00ff00ff00fff0f0f0f0f0f0f0faaaf000faaaf000
  | 0, 12 => 0xaaaaaa00aaaaaa000005000555555555fffc0000fffc0000ccccccccccccfffffffefffe00000000fffe0000fffe0000aaaaaaaaaaaafffffffafff0aaaa0000
  | 0, 13 => 0xf0f0f0ff0f0f0f0f0000000aaaaaaaaaaaaaa00ffff0000fccc0000fcccfccc00000000fcccfcccfccc0000fffffccc00000000fccc0000fccc0000
  | 0, 14 => 0xffffff00ffffff000f0f0f0f0f0f0000aaaaaaffaaaaaafffffa0000fafa0000ffaaffaaaaaaaaaa00ff00fa00ff00faaaaa888888888888f0f0f0f000000000
  | 0, 15 => 0xfaaaffaafaaaffaafafafafaaaaaaaaaaaaaaaaa88888888fffffffff0f0f0f0ccccccccc8c8c8c8aaaa8888aaaa8888ffaa0000aaaa0000aaaaaaaaa8a8a8a8
  | 1, 0 => 0xfcfcfcfc000000000000fff00000fff0fafaffffaaaaffffff00ff00ff00aa0000ff00f000ff00f0aaaaffffaaaaaaaaff00ff00f0000000ffff0000fff00000
  | 1, 1 => 0xaaaaffaaaaaaffaaaaaaaaaabbbbaaaa3333333333332222aaaafafaaaaafafaffffffffff00ff00fcfc0000fcfc000055555555555500003333333333223322
  | 1, 2 => 0xfffff0f0f0f0f0f0f0f0000000000000ffffffffccccccccfcfccccc00000000ffff0000ffaa0000aaaa0000aaaaaaaafafafffffafaffffa0a0f0f0a0a0f0f0
  | 1, 3 => 0xf0f0f0f0f0f0c0c0aaaaaaaaaaaa8888f0a0f0a0f0a0f0a05555505055555050aaaaaaffaaaaaaaafffff0f0fffff0f0f0f0f0f0f0f0a0a0ccccccccccccccff
  | 1, 4 => 0xff00ff00ff00f0000055005555555555fffffafaffffaaaaaaaaffffaaaaffffffff0000ffff0303aaaaffffaaaaeeeef0f0fffff0f0ffff0000f0f00000f0f0
  | 1, 5 => 0xffffffffffffaaaaffffaaaaffff00000000ffff0000cccc0000ff00ff00ff00cc00ffff0000ffcc00005555555544444444ffffccccff00cc00
  | 1, 6 => 0xff00ff00f000f0fc00fc00fc00fc00fefeaaaaaaaaaaaaffff0000fefe0000ffaaaaaaffaaaaaa0033003300330033fafafa00fafafa00fafaaaaaaaaaaaaa
  | 1, 7 => 0xff00f000ff0000fffcfffcccccccccfafaf0f0faaaf000ffffffff0000ffffccccffff000000000000fcfc0000fcfcfafafafa00000000aaaaaaaaaaaaa0a0
  | 1, 8 => 0xaaaaa0a0aaaa0000ff00ff0fff00ff005555500055555000ccccccccddddddddaaaaff00aaaaff000f0f0f0f0f0a0f0affffffff555500005555000000000000
  | 1, 9 => 0xf0f00000f0fffeeffeeaaaaaaaaf0c0f0c0f0c0f0c000550055ffffffffaaaaaa00aaaaaaaaffffffffff000000ff00ff00aa00aa00fffff0f0ffff0000
  | 1, 10 => 0x11001155555555000f000f000f000fffff0000ffff0055ffff0000aaaa0000aaaaaa88aaaaaa88fffaf0f0f0f0f0f0fa00fa00fa00fa000f0f0f0f0f0f0c0c
  | 1, 11 => 0xfffffefe0000000055550000555500000f0f0f0f0fff0fffff00ff0fff0fff0fffff0000fafa0000f0f0f0f0f0a0f0a0ffff0000ffff00ff3333333333330000
  | 1, 12 => 0xaaaaaaaa8888aaaa00ff00ff00fc00fcffccffccccccccccffff0000fcfc0000aaaaaa00aaaa0000aaaa8888aaaaaaaaffffccccffffccccffccffccff00ff00
  | 1, 13 => 0xcccccccc8888cccc0000ffff00000000fafaaaaa000000000005000500050005ffff0000ffffffff00000000ffff00005555550055555500fffff00000000000
  | 1, 14 => 0xaaaaffff8888ffffaaaafffaaaaafffacccccccccc88cc885555444444444444ff00ff00ff00ffff0f0f0f0f0f0f0f00aaaaaaaabbbbbbbbfafac8c8aaaa8888
  | 1, 15 => 0xf0f0f0fff0f0f0fffffffffffffff0f0ffffaaaaaaaaaaaa00000000ffffffccff00ff00fa00fa00555555505555555000ff000000ff0000000000ff000000ff
  | 2, 0 => 0x505050505050505fcfcfcfcfc00fc005555555555554444f0f0f000f0f00000ffffffccffff0000aaaaa8a8aaaaa8a8feeefeeeaaaaaaaa0f0f0fff0f0f0fff
  | 2, 1 => 0xff00ff00ff0fff0fffffccccccccccccf0f0f0f0ffffffff00000000f0f0f0f0fffffffffafa0000cccccccccccc8888ffaaffffaaaaaaaa0f0f0f0f0f000f00
  | 2, 2 => 0xff00ff00ff03ff03aaaaaaaaaa88aa8805050f0f5555ffffffffffff00ff000000ff00ff00000000ffff0005ffff0005fffcfffcfffcfffcfafaaaaafafaaaaa
  | 2, 3 => 0xffff0000ff00fcfcccccfcfcccccff00ff00fc00fc005555555555555050fffcf0f0f0f0f0f00f0f0f000f0f0f000000000000ff00fffffffaaafffffaaa
  | 2, 4 => 0xffccffccff00000088aa88aa88888888fefefefeaaaaaaaaffaaffaa00000000ffff0f0fffff00000f0f00000f0f000000ff0fff00ff0fffaaaafefeaaaafefe
  | 2, 5 => 0xf0f0f0f0f0f0f000ffaaff88aaaa8888ffffffccffffffccaaaa0000a8a80000ffee0000aaaa0000555500005555555500ff00ff00ff0000ff00ff00ff00ff55
  | 2, 6 => 0xaaaaffff8888ccccf0f0f0f0f0f5f0f50555000005550000fffffffffcccfcccf0f0f0f5f0f0f0f5faaac888faaac888fefefcfcaaaa0000ffffffff00000303
  | 2, 7 => 0x5555000044440000aaaaaaa0aaaaaaa0ffccffccffcc0000aaaabbbbbbbbbbbb03030303ffffffff05550fff05550ffff555f000f555f000fca8fca8fca8fca8
  | 2, 8 => 0xaaaa00a0aaaa00a0ffaaf0a0aaaaa0a0ffffffff00f000f0dcdcccccdcdccccc0f0f0f000f000f00fff0fffffff0ffff00ff00ff0fff0ffff0f0f0f0f000f0f0
  | 2, 9 => 0xff00ff00ff00ff33fff0fff0ffffffffaaaa0000aaaaffff0000000055555555fffcfffc00000000ff00ffffff00ffff0000ff000000ff00ff00ff00ffffffff
  | 2, 10 => 0xfffaaaaafffaaaaafff0ff00ff00ff00faaafffffaaaffffaaaaa000aaaaa000aaaaaaaaa888a888fffcffccff00ff00eeeeffffaaaaaaaaffff0000f0000000
  | 2, 11 => 0xfefeeeeeaaaaaaaaaaaa0000bbbb0000f0f0f0a0f0f0f0a00000ffaa0000ffaa00000000ff00ff0000ff00fc00ff00fc33333333333330300000fffa0000fffa
  | 2, 12 => 0xf5f5f0f0f5f5f0f05050000050500000f0f0f0fff0f0ffffaaaaaaaaababababaaaaaaaaffffffffff00ff03ff00ff030000ffff0000aaaafffcf0f0fffcf0f0
  | 2, 13 => 0xffffff0000000000fffcfffcff00ff0088aa888888aa8888aaaa0000aaaaa0a0fffffcccffff0000ff00ff00ff0fff00ff55ff0055550000aaaa0000bbbb3333
  | 2, 14 => 0xaaaa00ffaaaa00fffffffcfcffff00005555444455554444aaaaaaffaaaaffffaaaabbbbaaaabbbbfcccfcccfcccf000aaaaffffbbbbffffffffffffffffff00
  | 2, 15 => 0xffffff00ffaaff0000ff00ff00f00000ffffaaaaffffaaaa0000ffff0033ffff00ff00ff00ff00aaaaaa3333aaaa3333aaaaffffaaaafafa5555554455555544
  | 3, 0 => 0xfff0fff000000000ff0fff00ff0fff000f000f000f000f00ffcc0000ffcc0000fcfcfcfca8a8a8a8fffff0f0aaaaa0a0ccccccccfffffffffffcccccfffccccc
  | 3, 1 => 0xffff0505ffffaaaa00aaaaaa0000aaaaffeeaaaaffeeff00cc00ff00cc00faaafaaaf888f888fffff0f0ccccc0c0ff00ff00ff00ff0f0000ffff0f0fffff
  | 3, 2 => 0xffccccccccccccccfafafafaaaaafafaffff0000faaa0000ffaaffa0aaaaa0a00003000300030003fffffffffaaafaaafaaafaaa000000000000ffff0000ffaa
  | 3, 3 => 0xaaaaffffaaaa0000aaaaababaaaaababffff0000fffc0000fcfcfcfcf000f000ffffff00ffccff00ffaaffaa888888885555555554545454f0f0f0f0f0c0f0c0
  | 3, 4 => 0xf500f000f500f000aaaaafffaaaaaffffafafafaaaaa0000fffffffc000000000055ffff5555ffff0505050555555555fffffcccfffffcccffaaff00faaaf000
  | 3, 5 => 0xffffffccff00ff0000000303ffffffffaaaaa888aaaaa888fefeccccccccccccf0f0f0f0f0fffffffffffffff000f000aaaaaaafaaaaaaaffffaff00fffaff00
  | 3, 6 => 0xffcc0000cccc0000aaaaaaaaaaaabbbbfaaafaaafaaa0000ffffffffffcc0000fffffcfcfffffcfccccccccccdcdcdcd000f0000000f000000003333ffffffff
  | 3, 7 => 0xfffaf0f0fffaf0f0ff00ff00cc00cc000000ffff0000ffcc3333333322222222fffafffaf0f0f0f0faaaf888faaaf8885555050555550505fcfccccccccccccc
  | 3, 8 => 0xccccccccc888c888aaaabbbbaaaaaaaaccccccccccccdddd0055000055550000fefefefe00000000ff0fff0fff00ff000555ffff0555ffff5555505055550000
  | 3, 9 => 0xff00f000ff00ff00aaaaaaaaaaaaafaffaaafaaafaaaf000ffff0000fffa0000000f000f00000000ffff0f00ffff0f00ccccccccddddccccfaaafaaac888c888
  | 3, 10 => 0xfffffffffafafafafffffcfcf0f0f0f0ccccffffccccffff00003333000033330101010101010101fffcfffcfcfcfcfcffffffffffffccccfffefffefffefffe
  | 3, 11 => 0xfefefefefefefefeffffffaaaaaaaaaaf0f0f0f0f5f5f5f500000000ffffaaaa000000000fff0fff0f0f0c0c0f0f0c0caaaaaaaaffffaaaaeeeeeeeeeeeeeeee
  | 3, 12 => 0xffffffffccccffffccccccccccffccffffffffff0000ff00ff03ff03ff03ff03fffffff0fffffff0ffeeffeeeeeeeeeefffffffff0f00000ff000000ff00ff00
  | 3, 13 => 0xffff0000ffff333300ff000000000000f0f00000fffffffffff0fff0ff00ff00ffffff00ffff0000ffffffaaffffaaaaffaaffaafffffffffffffffffcfcfcfc
  | 3, 14 => 0xf0fff0fff0f0f0f00000fafa0000fafaffffeeeeffffeeeeffffff00aaaaaa00fffffffffff0f0f0afaaafaaafaaafaaffffffffffaa0000f0f0f0f0a0a0a0a0
  | 3, 15 => 0xf000f000f000f0ffaaffaaf0a0f0a000ff00cc00ff00cc000000000f0f0000ffffffff0f000f00ffaaffaaffaa0000ffffccccffffffffff00000000000000
  | 4, 0 => 0xffffffffffeeffeef000fffff000ffff0f0f0f0f00000000fffffffffff0fff0ffffaaaafafaaaaaffffcccceeeecccc00000000333333330f0c0f0c0f0c0f0c
  | 4, 1 => 0xfefe0000fefe0000ccccfcfcccccfcfcffffffaaffffffaaffffffffffccffccababababababababffccccccffccccccffffffffffaaffaa000000ff0000ffff
  | 4, 2 => 0x5500000055000000ff00ffffff00ff00fffffffffffcfffc00000000000000ffffff0055ffff0055f0f00000ffff0000ffffffff05050505fcfca8a8fcfca8a8
  | 4, 3 => 0xaaaa000088880000ffff0000ffffff00ffffffffffffffaaffaaffffffaaffffffffffffffffaaaaffccffccffffffffeeeeffffeeeeffffaa00aa00ff00ff00
  | 4, 4 => 0xccccffffccccccccffff0000ffff0f0ffffffffffcfcccccfcfcfcfccccccccc0000555500005555fffafffafafafafaf0fff0f0f0fff0f000fc00fc00fc00fc
  | 4, 5 => 0xffffff0033ffff0033ffffffffaaaa00000000ccfcccfcccfcccfc00ff00ff00cc00ccaaffaaffaaaaaaaaf0f0c0c0f0f0c0c000000f0f00000000
  | 4, 6 => 0xfff0ff00fff0ff00f000f000fffffffffeeefeeefeeefeee00000000ffffccccfffffff0f0f0f0f0ff00aa00ff00aa00fffff0f0fafaf0f0ffaacc88ffaacc88
  | 4, 7 => 0xffeeccccffeeccccffffaaaaf0f0a0a00033000000330000afafaaaaafafaaaafffffffffffffff00055000000550000ff00ff00ffffff00fff0f0f0fff0f0f0
  | 4, 8 => 0x55005500000000ffaaaaaaaaaaaaaaeeeeeeeefffffffffafafafaffffffffff00ff33ff00ff330000000005050505fcfcfffffcfcfffffffff0f0ffffffff
  | 4, 9 => 0xaaaa0000ffff00000f0f0a0a0f0f0a0afffffcfcccccccccfffffffffffafffaff00ff00fff0fff0cfcfcccccfcfccccffff0000eeee0000ffffeeee00000000
  | 4, 10 => 0xffff3333fffffcfc00000000000000ff00ff00aa00aaff000000ffffffffff05ff05ff05ff05ff00fa00ff00fa00f0f0ffff0000ffff05050505ffffffff
  | 4, 11 => 0x330033fffff000fffff000cfcfcfcfcccccccc00000000000f000ff0f0ffff00000000fffffafa00000000aaffaaaaaaffaaaa0000000000003333
  | 4, 12 => 0xfffffefefffffefe0033003300000000fffffffff0f0ffffaaaaffffffffffff0000000000005555fff0fff0f0f0f0f0ccccccccffffccccccffccccccffcccc
  | 4, 13 => 0x333300000000fffffffffff000000000003300000033ffccffccaa88aa8800330033ffffffffffccffffffccffffffffff00fff0ff0000000000ffaaffaa
  | 4, 14 => 0xfffffafafffffafaaaaaaaaaffaaffaafffff0f0ff00f000fffffff0ffff0000fffffcfcffffccccffffffccffccffccffaaaaaa000000000f0a0f0a0f0a0f0a
  | 4, 15 => 0xfffaffaafffaffaa0000ffcc0000ffccff00ff00ff33ff33ffffaaaaffffffffc0c0c0c0f0f0f0f0fafa000000000000fffff0f0fcfcf0f000000000fcfcfcfc
  | 5, 0 => 0xffccffcc0000000011111111f0f0f0f00000f0f0fffcffccfffcffccfcfcfc00fcfcfc00ffffeeeeaaaaaaaa0000ffff0000ccccfefefefecccccccc
  | 5, 1 => 0xddddccccddddcccc00000000fffff0f0ffffff00ffffffffcccc0000ffff000000005555ffffffffffff0033ffff0033cccccfcfcccccfcfffffccccf0f0c0c0
  | 5, 2 => 0xf0000000fccccddddccccddddaaaaaaaaaaffaaff00001111000011110000ffff5555ffff000000ff00ff00ff00000055000000550000000033330000
  | 5, 3 => 0x333333003333330303030333333333ccccccccfcfcfcfcffffccccfcfcccccccddccddccddccddffaaffaacc88cc88f0f0ffffffffffff0505ffff0505ffff
  | 5, 4 => 0xffffffaaff00ff00ffffeeeeccccccccffffffffeeeeeeee000055555555555500000f0fffffffffffffffffffffffccfffffff000000000fefeaaaafefeaaaa
  | 5, 5 => 0xf000f0f0f000f0f0ffffccccaaaa8888f000f000ff00ff00ffffeeeeeeeeeeeeffffffaaffff0000fffffffcfffffffcfffffffffafaaaaafffffff0fff0fff0
  | 5, 6 => 0x55550000000000ff00aa00ff00aaff00fff0ff00fff000000fff00000fffc0c0f0f0c0c0f0f0ffffffff03030303fffffafafafafafaff00ff55ff00ff55
  | 5, 7 => 0x5555000000000000fff0fff0fffffffffffff000ffffffff00003333ffffaaaacccc8888ffffffff000000fffffffff0ffffff00fffffffafffffffa
  | 5, 8 => 0xffffffffffffeeeeffffffff00005555ffff0000ffff5555ffffaaaaeeeeaaaaffeeeeeeffeeeeeeccccfffffffffffffefefefeeeeeeeee0000333333333333
  | 5, 9 => 0xf0f0a0a0f0f0a0a0ffeeffeeffeeffee0505555505055555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1003000c02004003
  | 4, 0, 0 => 0x801018054010020280040100902007401003018054
  | 5, 0, 0 => 0x640e0340c0ad4040a8290380d5008130a00d04942104c2007c22509c130982503141904c0e034225090230380d0894210602007c0c50101e04c1d0354040081c06c1a5064180380d03140203c0e03017501002058150514130380d048115010090400d03140f0380d0300b5
  | 5, 0, 1 => 0x8350340c0c14040b80d0302b5010020e40d0314380dc0e07c0c5064130d80d03140400835034225010340983305d404008320340c50100204c3106d4130b80d0303050100901c0603540203c0d0302f5010130b80d0894210801f0302b50b4130800d0894020b0280340c5
  | 5, 0, 2 => 0x841308025031404008130001b5010021144403540410c26034335010231082205d40404c2e0344150600e07c0c1014040180d0303f50080f0380d0894130800d0301150103e0980d089404008160f43c504c0e0340c04543b04c260343350101c0201b02d4040e806088175
  | 5, 0, 3 => 0x4c0e07c0c04542d04c200344850100213c4e0f541904c0e034125010020583d1354041302e0340c50d026034330c143812c0e034225084130801f12142704c2607c0c5010020583d129404008490000c5064130380d12140400c06030175010020703d11d404008460180d5
  | 5, 0, 4 => 0xe037038540314040d02e0340c504c0e030170454040083503412508c42034220c1402004130380550102314c0d08940404c2e034125010021440605d4020700806c305010520380c05d404144060340b5010020201b14142104c2007c125010020583d05543a0180d088305
  | 5, 0, 5 => 0x8510180d0c141904c0e0346150100202806015404008600180d504c0d0302f0454040085f0180d517802004060354040085d0340c50080f1700d0314040085b0340c5064130380d031456168590340c5010020583d1614210381f03057500c060340c0c1456154490340c5
  | 5, 0, 6 => 0x8160f4150c14040081c0201b5084131a80e03146904c680380c5010520380d19d41904c0e030175010020180d19940400c13038055010650180d08941904c0e1900c5064130381f03140218c060340c5010620180d0314040081c02007504c0e034220454040583d0540b5
  | 5, 0, 7 => 0x6c04c6b0380c5010020d40c05d4130380d1201151780400c060354040d40d0300b5
  | 6, 0, 0 => 0x4008510180d0318000100204c0d030766000040380d1202b02d80001002004060340c60000400813034750bd8000900204c0e0340c6000041d07304c0e035800010020380d0307260000204c0e034710c1800010020d00c05c2f600027008130381f031800008130384805c306000021c00d0302b1bd8000100204c4408817600004008161b80d031800008130380d1b4306
  | 6, 0, 1 => 0x400813034820bd8001a40204c080380c60000404c050302f02d800008810380d0303060007708c0e030170c18000108004c0e0342260000404c7f0380d02d800008131f80e05c30600004008131100d1f58001f00204c701ec0c600004008130800d1e98000087904c0e0343060000204c0e034780c1800010020386705c2b6000041dc231080c05d80004c0e0881702c306
  | 6, 0, 2 => 0x4008130388c05d80022c0203c0e0340c60003b04c8a0380d0318000100204c2003489600000010030180d0314000100204c0e030886000040082c21c0d031800010130380d08886600004008090200e0318000100204c850380d6000130380d1f40b0c1800008840380d030306000041f80e0342b02d800010020380d0cc8360000404c200301702d8000100204c530347a6
  | 6, 0, 3 => 0x40701b0180d02d8000109704c8a0340c6000040081303898031800010130380d0303f60005625c132580d0318002540204c940380c60008b24c370380d031800008130389205c3060000204c44030170c18000101306c0d2400b60000404c910349002d800008130380d23c3060000204c0e034610c1800010020600e04817600004008130380d2398000100204c0e0308d6
  | 6, 0, 4 => 0x40080e0349e0ad800010130380d2880b6000040081306c050bd800010132840c05ca06000040081327c0d279800010020583d2740c6000040082c0340c051800010020d00e03467600004008130349c0bd800010020b00e03448600004008130380d26d8000109a04c260940c6000041100d0302b02d8000b40204c200340c600004008132641f0318000100204c360340c6
  | 6, 0, 5 => 0x404c420341202d800010ac2ac0e0340c6000042a8130380d031800010342840d0300b60000204c0e034a90c18002a0020dc0e0340c600004008a70380d089800010020380d1b42b6000021382c0380d0c1800000210600e07c0c50000204c0e034a60c18000900204c530340c6000040b00e0342202d800010a504c290380d600004008180380d291800010a304c0e0340c6
  | 6, 0, 6 => 0x42cc1301c0e035800010020380d1e02b6000040382205c2b02d800010020f406030b260000212406034120c1800010130381f2900b60000408cb10380d0318000ec0204c0d0302f60000425c0204cb00358000100204c640302f6000020d00e034330c18000100204c2e0340c6000040080e034710ad800010020384805c2b60002104c0d0302f2bd8002b80204c0e034ad6
  | 6, 0, 7 => 0x4008be0180d0318000100204cbd0380d60000404c080381202d8000b00e0340c02c306000bc04c0e2ec0d031800010132840d030ba6000040380d1f42b02d800178022e40e0342b600004268130980d2e1800010020380d030b7600004008b60380c2c98000100204c0e03441600004008132d40e0358000081321c0d0306f6000042d0130380d031800010021f80e05c2b6
  | 6, 0, 8 => 0x4008130380d3158000100204cc40302f60000404c0e034c302d800158210380d0482b6000040380d0308302d8000080e0347a0ac30600004008340380d12180022c371100d0300b600004008ab0380d1e98000100204c0d030c260000400844030170ad8003040204c0e034c06000040080e0340c2fd800008a70380d030306000040081c06c0605d800010020380d1842b6
  | 6, 0, 9 => 0x5e008130380d331800008130380d32c306000040080e034a90ad8000107404c0e0340c6000ca0084b0380d0318000100204c15038056000040081c3240e0158000100204c420481760008b008370380d1b580001002058580380d6000c80b4130380d0318000100204c6e034126000040d00e0342202d8000380c05c2b02c3060000404c0e034c702d800010023180e0340c6
  | 6, 0, 10 => 0x400c490180d031800010020180d088d660000400818034480bd800010d504c0e0340c600004008131080d291800010d4024130380d60000404c0e034d302d80001002348130340c6000040081c0f4d10358000b4022ac0e0340c600004008130340c341800010130980d088cf600004008ce04c0e0358001f0020b070034226000040e8060340c02d800010020701b3340d6
  | 6, 0, 11 => 0x400813034de0bd8000100204c0d088dd600004008dc0380d031800010db0b00e0340c6000040080e0301720d800010130388f05c0b60008b008371100c05d8001582104c990340c6000340380d0300b0c18000100204cda0140c600004364130380d0898000100203c0e0340c60000204c0e034a40c18000100204c3d33422600004008130380c3618000100204c0e034d76
  | 6, 0, 12 => 0x204c3d3340c0c18001582104c0d0302f6000020180d030d60c18000100204c0d38c2f6000040084604c0e035800084180380d030af60000204c0e034e20c180000813034670bc30600004384180380d12180001002380080380c600004008130200e291800010020d00e088176000df008130380d03180004c260340c33c30600004008130f4470318001582104cb00380d6
  | 6, 0, 13 => 0x400c130380c05d800158130381f03040600056078131c00d031800010130380d39c0b6000040080e0340c39980022c370380d0480b6000041dc23038050318000b402394130380c600002028060340c0c18000100204c7e0380560000404c990340c02d8000100204c20030d8600004008340380d1f58001f0e404c700340c6000040083a0180c05d800010020600e1900c6
  | 6, 0, 14 => 0x400813110050318001780204ced0380d6000020d00e030170c1800010020380d2902b6000041dc23034220bd800010130340c0bc0b600004008060340c3b18001f0021c00d0482b600004008131080d1d58000100204c3d0343c60000204c0d030dd0c18003ac130340c0bcea6000130380d030400458000107708c0e034e96000563a0130380d0318000100204c5c034126
  | 6, 0, 15 => 0x204c0d1202f0c1800084130380d088af60000400813034f10bd8000100204c7b0302f600004008130d80d185800008130380d20830600013038050300b0c1800010020602007c0c60000412406034a402d8000100204cf00380d6000040dc440340c02d80001013038ef0300b6000040083e06c0d0318002f0130380d048ee60009a04c26034220c1800008130380d1d4306
  | 6, 1, 0 => 0x10520380d03140001013038f50300b60008b008370381205d8001dc230340c0bc30600004008160400d031800000040d02603422500004008130380d3d18000100204c9903017600004008f30800d03180001002034670bc2b600013034220bc0b0c1800010020600e0343360003b008130380d0898000100204c0e19022600004008130340c3c9800010260340c0accf6
  | 6, 1, 1 => 0x204c0d2482f0c1800008130380d030fc60008b008370380d291800010020600d0482f600004008131081f031800010020a40e0342b6000023ec0e0340c0c18000100204c0e034fa6010550081c0380d031c000081306c0e01430600004008420340c3e5800010230380d19cf860000404c0e034f702d800010130380d3d80b60000204c0e0349c0c18000101301c0e034a46
  | 6, 1, 2 => 0x4008093240e035800010020380d1d42b600004008130801f0898000100204c0e03505600004008371100c05d800008130386403030600004008134100d38d800008130381f0303060000440c230380d031800010020d00e0350260000404c0e2901702d8000100204d010380d60000404c0d0310002d8000100204cff034756000fe078131c00d031800010fd024130380d6
  | 6, 1, 3 => 0x404d040340c02d80042c2104c0e0340c600004008130810a03180000813088170bc30600056084180380d03180001002034480bc2b60007304c0e0340b0c1800010db04c0e0140c60007c04c70034a402d800010d404c200340c6000040090904c0e0358001f00204c870341260000404c0d0310802d8000100204c0e01507600004008164180e031800010020600e034de6
  | 6, 1, 4 => 0x40080e0349c0ad800010020700e0301a60000204c2007c0c0c1800011110180d0300b60000204c0d1f42f0c18000101e04c0e07c0c60007c0082c21c0d0318000105a08c0e034226000040084c0380d031800010d404d100380d600004034220bc2b02d8000110f0380d0300b60010e0081321c0e03180000004008510180d50000408c420340c02d800008134340d0890c6
  | 6, 1, 5 => 0xd0302f0ac0b0c1800010020b00d0882f600004460131280e0358000ec020380d0302b600056084180800d0318000100204c0c05d08600004009170380d031800010130380d4580b60000400c1b0180d0318000100204c0e035156001140080e0340c44d8000100204c0c05d00600004448130380d03180022c4b0380d0300b6000040081b038050ad800010020380d120576
  | 6, 1, 6 => 0xeb04c0e034223a98000e8130380d08830600004008130400d049800010180800d0300b600004008131080d3798000100204c53034676000040082205c2f0ad8000100243c0e03017600004008231080c05d8000100204d04030176000040091b04c0d031800010130388205c0b6000041dc230340c469800008371100d0311960000204c1b2740d0c1800008180380d120306
  | 6, 1, 7 => 0x40083403805031800010130380d0891f6000020b00d0302f0c1800010020b00e0940c600056084131080d031800010020801f0302b6000042b0134780e0318000084e04c0e0343060007c0090f1c00d0318000111d0380d0300b6000040080d1f42f0ad8000103804c0e03422600004008132740d41d800008130380d37830600004078130380d0cd8000100204c0e0351c6
  | 6, 1, 8 => 0x3b008130380d1e9800158130380c05c406000040080d0302f20d800010130348f0bc0b6000040080e035260ad800010134940e0340b60000404c1d0380d02d8001582104c200342260000404c4d1100d02d8000101c3440e0340b60000204c0e034e30c18041540204c3d0340c70005e490130380d02d8000112304c0d031226000040080e03422485800010130380d4800b6
  | 6, 1, 9 => 0x41dc231080d0898000109304cda0340c600004008130381f2258000090d0340c0ad0c60000204c0806c0c0c1800010130980d104cf60000400834034220bd8000080c05c2f0ac30600004009280380d031800000130380d03011500004268340980d0cd800010e404c0d0302f600004008130200e3798000100249c0e0340c60000425c1301c0d03180022c020dc0e07c0c6
  | 6, 1, 10 => 0x400c130340c0bd8000080e0340c48430600004008130200c41d8000100204c0d34c2f60000404c0e0352a02d800010020b00e034b8600004008180800c05d800010020380d1212960000404c200342202d800010d42100e0340c600004008430380d0898001582104c080380c6000130380d0300b0c18000105104c0e0340b600004058150380d02d800010db070130380d6
  | 6, 1, 11 => 0x10231080d19d4000102104c200342260000400842034670ad800008340340c0bc306000040092e04c0e035800010020d00e0940c60000424c160380d031800008370380d0491960000204c44034220c1800010230380d048f86000044b4230380d19d800008130387b03030600004390130380d4b18000100204c1f030766000040092b04c0e035800010022100e4280c6
  | 6, 1, 12 => 0x210c0e0340c0c18001582104c0e1500c60008b008370380d0cd8001582104c9f0340c60000404ca103422281800010933240e0340c600004008130740e05d8000080e034670ac3060007708c420340c0c18000100204c4d110176000040080e0341215d80001002070d10381760005e0092404c0e05d8004c00204c0e0340c60000404c080380c02d8000100204d2f0346d6
  | 6, 1, 13 => 0x4008130380d4d5800010021441303817600004008130f44a0358004d00204c6b0380c600004008134cc0d0318000100204c361900c600004008e51100d0318000100204c3607c0c60002104c360340c2bd8000100204d320380d600004008134c40e0358000100204c0d0491a6000130800d0300b0c1800010130380d0f00b60000404c0e0cc1702d8000109a04c26048176
  | 6, 1, 14 => 0x132840d030a00c1800008371700d03119600004008130380d4dd80001013048170bc0b60000436c130380d031800010020b03d0341260000404c0e1500c02d800010020d00e034b86000041dc230386705d8000103804c0e1500c60000404c9f0340c02d8000109a04c26034a4600004008130802205d800008180380d0483060000404cff0340c02d8000100204d360340c6
  | 6, 1, 15 => 0x56084130380d1e9800010161100d0300b60000404c0d2902f02d8000100204c0e0353c60007c008130340c4ed800010022ac0e03448600004008130380d4e9800010020387b0302b60000404c0e3781702d8000642104c0e0340c600004008134e40e035800158210800d0302b60008b008370380d3798000100204d3806c0d600004008130800d1f5800010020582c0f40c6
  | 6, 2, 0 => 0x20701b0180d0c180001002124060353e600004008130380d4fd800010130380d4f80b600004008133fc0c05d800010020b07003412600004008340980d0cd8001582104c0e034896000040081b0180d141800010200340c0ac0b6000021f80e0342b0c1800008130800c05c3060000400813038170f18000853d04c0e0340c60000404c0e3bca402d800008130140c0bc306
  | 6, 2, 1 => 0x404c0e0348902d8000000204c280340c500004009420180d0318001582104c0d03076600004124060301702d8001780204c0e034ad6000040080e034124a58000083812c0e0340c6000040081314c0d049800010020380d04941600004008131700d031800010020241303805600004008160f415031800010d404c0e034a4600004008490180d1e9800010135000d0300b6
  | 6, 2, 2 => 0x404c0d0307602d800010020380d51c2b6000040094604c0e035800090130380d0300b6000043911d0380d031800514020380d03113600004390130380d0898002f0130380d030ee6000040080e0342220d80015821164130340c60000400813290170bd8000100204c310380c60000204c42034120c18000100204c0e510de600004008130340c50d800010a10340c0aca06
  | 6, 2, 3 => 0x204cb90380d5318000100252c060340c6000040090f0340c0bd800008130200e048306000045280e034125258000101e0b00e0342260000404c850380d02d80001002520440340c60005a0084b0380d0318000106c04c080380c60000404c0d2082f02d800010020e80603422600056084130d80d031800010022ac0e0347d60000400820030170ad800010020140c0bc2b6
  | 6, 2, 4 => 0x8b0084b0340c0bd800008340380d0883060007c008131c00d1e9800010130d80d0300b60003b268130980d0318000100204c0e224176000e404c0e0340c0c18000100253c0e0340c6010020841306c0e015c001582104c1f0302f600004268130981f0318000094e0180d030306000020380d030830c180004c0e0348f02c306000130380d1840b0c18000100204c0e0354d6
  | 6, 2, 5 => 0x4008130200e54d800010025480e0340c60000400813039510358000104c0980d030cf6000ae04c0e034ad02d800158130340c0bc40600004070080380c02d800010022ac0e0341260000404c440341202d8000083a0180d030306000040583d0180c02d800010021080d0482b600056540130380d031800010180380d2900b600004008a70380d1218001f0131c00c05c0b6
  | 6, 2, 6 => 0x4008130380d3a5800010020380d0315a600004008130380c5658003282104c0e0342260000404c0e0344102d800010130380d03158600004009570180d0318000105a008730380d60000425c025580d0318000100204d550380d60000404c0e0355402d80000c130380d03030600004058b60380c02d800008130380d34c3060000400813030171d98000101307c0c0bc0b6
  | 6, 2, 7 => 0x4008130800503180001013034330bc0b600004008130380d5798001582104c0e030d8600004008134940d0bd800010135740d0300b600004008131101205d800010033440e0340c6000040082c0380d1e18000085c0340c0ac30600004008371100d0898000100904c420340c6000043900e0340c0ad800010130380d2915c600004008130d80c05d8005200e0340c02d5b6
  | 6, 2, 8 => 0x41dc23034670bd80004c0e034a402c3060000404c0e030d802d800010025880e0340c600004008130384105d800010131080d2900b60000204c0d0302f0c18000109a04c26034de60000404c0e034a4585800010130380c0680b600004009600180d0318000100204c44034a46000560b4130340c0bd800010020380d34c2b6000130381205c0b0c18000100204d5f0380d6
  | 6, 2, 9 => 0x3b008130980d0318000100204c0e0356860000404c0d3782f02d8000100204d6703566600004008135940d031800010020580d030dd60000404c4a0380d02d8001f0021c00d030b7600004008130380d5918000100204d2f07c0c600056084180381f031800010771480e0340c6000025200e0301756d800008130380558c306000020dc440340c0c18000100204d10038056
  | 6, 2, 10 => 0x40080e0356d0ad800008130380d5b030600004084131280e035800010180381f0300b6000041dc230380d1d58000100204c200940c600004384130800d0898000100229c0e034126000560600e0340c1018000116b04c0e0340c6000040096a0380d031800010130200e2900b60000400813034224218000100204d5d03017600004008130540e07d800010025a4130380d6
  | 6, 2, 11 => 0x56084130381f0898000100204d720380c600004008130380d5c58000100204c540302f600004009110180d0898000100217c130380d600004084180381f03180017802004130380d60000204c0e290170c18005c16f08c0e0340c6000040090f0380d0898000082c4340d03030600004008231080d089800010025b8060340c6000040092404c0e0158000100204d04034226
  | 6, 2, 12 => 0x208c420340c0c18000100204c0e0357460000204d040340c0c18001582104c0e4280c60005604c0e0342210180004c0e0348202c306000040081303864121800010021300e0343360000400813035730bd800084130380d120af600024008130380d34d8000100204c20034b860000400813378170bd8000100204c4a0381760008b0084b0380d089800008130340c420306
  | 6, 2, 13 => 0x4008130380d5e98000100204c0e035796000560b4180380d0318001f0020b07003412600002444060340c0c18000100204c0e03578600004008130340c46980001002180130380d600004008130380d5dd8001582104c0c05c2f600004008131f80e07d8000080d0882f0ac3060000243c0e0340c0c18005d82104c0e0340c60000404c0e07c2202d800010130380d5d40b6
  | 6, 2, 14 => 0x45f4131280e035800010024740e03422600004008130801f121800010130380d0317c6000040080e0340c5ed800010020281303805600004008131101f031800010131340e0340b600004008130f4cd0498000116f08c0e0342260000400806034123598000100206020034226000040088403805031800010130390a0300b60005e008132e40e0158000100204c0d4f82f6
  | 6, 2, 15 => 0x4009800180d0318000110904c0e0340b600056084130540e0358001582104c0e03467600004008030180d0318000100204c082840c6000040380d1d42b02d8000080f0380d031196000045fc230380d031800010020340c4202b600013038640300b0c18000100204c0d2242f6000130381f0300b0c18001582104d2f0340c6000040080e0340c5f980000004008160f4155
  | 6, 3, 0 => 0x44398404c0e0318000100204c4d0381760000404c150380d02d800010130380d19c0b600002084180381f0318000101c3240e0340b6000024740e0340c0c18001582d04c0e034226000041dc230380d0cd800010134bc0d0300b600002060200340c0c18000100204c000380c6000bc04c0e034a43b98000100204d8306c0d600004608130980d03180000813039811f4306
  | 6, 3, 1 => 0x404cda0340c02d800008160540e034306000042b0180380d0318000100204c0803822600004008134780e1f580004c0e0343302c3060009a04c26034120c1800010340980d030cf6000040080e035160ad800010130380d089886000041dc23034120bd800011870180d0300b600004009860340c615800008134940e0343060000204c1d0380d0c18000100204c44034336
  | 6, 3, 2 => 0x4008133fc0d0898000100204c44034de600004009890380d03180004c0d0482f02c30600004008134bc0c05d800008130380d4a830600056084180380c05d800010130b80d030cf60003b008130380d0498001582104c7e0380d60007708c0e034670c18001780204cb90180d6000040081303864049800008130800d0883060002104c0e034122bd8000085104c0e034306
  | 6, 3, 3 => 0x4124060342202d800010131f80e0340b600004024135740d0318000100204c0e014a4600056084131100d0318001582704c260340c6000bc04c0e034823b9800008130200e030306000130380d3780b0c1800010021240603448600004008200340c4a58000100204c15038176000040081327c0d08980001002070c90381760000404c0e0344802d8000103804c0e034486
  | 6, 3, 4 => 0x4008133680c05d8003ac130380d248ea6000040380d0cc2b02d800010020584403422600004008130801f049800008130380d0f03060000204c0e0cc170c180022c020dc0e03516600004009250380d0ad800010020740e0342b600004628130980d0318000100229c0e0940c600056084130800d121804438020580e0180c70005e009240380d0ad8000100261c06030176
  | 6, 3, 5 => 0x4034120bc2b02d8001582104c0e0347d6000490180d0300b0c1800008134340d0490c600004008340380d27180000813048170bc30600069008130380d031800010020800d0882b60000204c0e1500c0c1800010130800d1200b60000204c9f0340c0c18000100204d8b0380d600056084130382205d8000100204c072740d60000404c0e0349202d800008133fc0d030306
  | 6, 3, 6 => 0x7c04c700342202d8001f00204c700344860003b008340380d031800010021240608817600004008131f80e05d8000100204c0e0358d6000040087904c0e035800008161100d030306000040082c0380d0cd80000813034a40bc30600004084130800d1218000100204c0c3602f60000204c0e035730c18000103804c0e0881760000204c0e378170c1800090026300e0340c6
  | 6, 3, 7 => 0x404c0e0340c641800010131b80d0300b600004008130800d1b5800010020b00d0482f60000204c0e0353e0c18001582d04c0e0347a600004008130380d1858000100204c420347a600004008130800d279800010130380d0318f600004008131080d4f9800010020380d6382b6000020800d0302b0c180001002124060347d6000040080e0cc170ad8044380204c870380c7
  | 6, 3, 8 => 0x4384131280e035800008130380d224306000041680265c0e03180001002048170bc2b60000212406030170c1800010136580e0340b6000040080e1500c0ad800010aa04c0e03516600004654130540e03580001002650130380d600004008060340c64d8000100204c2012017600192008136440e035800010023fc0d0302b60000400813034221d9800010131080c05c0b6
  | 6, 3, 9 => 0x4008160f4060898001582104c200341260007c008131c02205d800008130340c1d8306000040080e03412485800010db04c0e1ec0c600004008130800d1858000100204c36034226000040080d2902f0ad800158130380d03011600004008130200e1e9800178040080a0180d600004008136600d459800010130380d4dc0b600004008f30340c0bd8003ac130380d048ea6
  | 6, 3, 10 => 0x466c230380d031800010db04c0e030176000040099a04c0e035800010020b00e1ec0c60000204c360340c0c1800010130800d0480b60008b008370385403180022c023384b0380d6000041dc231080d0498000086304c0e0340c60007c008131c00d1f58000100204c1f0882f60000400813035750bd8000100204c6e03017600004188130380d0318000100204c0e035996
  | 6, 3, 11 => 0x4008130380d679800010020340c1d82b60000204c0e035540c18000100204c0e034a460000204c1f0302f0c180001013290170bc0b600004674130380d0318001f0700340c0ac0b60000204c44034120c18000106504c0e034226000020583d0180c0c18000100204d9c0340c600004508060340c02d800178130380d2b40b60000404c0e0340c0458000100204d0a0302f6
  | 6, 3, 12 => 0x204d5d0340c0c18001f0021c00c05c2b60000404c0e035a202d8000107708c0e034d3600004684131a00e0318000100204c0e088d86000040081c01c06035800010026802c0380d600004008130380d67d8000100204c0e0881a6000040081306c06015800010131600e0340b60016f00813038540318000101c04c0e0140b600004008430380d4098000001904c0e0340c5
  | 6, 3, 13 => 0x95008131ac0e0318000100204c0e0348260000404d550380d02d8000100204c5803817600004390130380d1f5800008130380c3603060005608413034220bd8006900204c0e0340c60000404c0e5440d02d800008130380c068306000040094a1080d031800010020700806c0d6000040081f0302f0ad8001582104c0e0140c6000bc04c0e030173b98000100204c0e035a36
  | 6, 3, 14 => 0x1002084134940e035c000114a0380d291496000e404c870380d0318000100204c0e05da260000400813034674018000103804c0d0882f60000204c0d3782f0c1800010130380d3a40b600004078130f40d0898000100269c0e034de600004008130380d699800008131280e0343060000204c0e0340c0458000100204da50380d6000040084901805031800010020381f030576
  | 6, 3, 15 => 0x4008136ac0d0318006a80212c0e0340c60005e0100204c0806d8000100204c0e035a96000130340c0bc0b0c18000101e04c70034226000040083a0180d049800010131100d2900b6000040081303864031800084130380d030af600056154130380d0318000100204c0d2482f600056084130400d031800010e404c0e03412600004009a80180d0318000100204cda3d40c6
  | 6, 4, 0 => 0x1af008370380d0318000100204c0e0346660000204c0e07c220c1800008130380d5d430600004384131a00e0318040841c04c070380d7000040080d3782f0ad8001f00204c700140c60000204c0e0340c6b98000100204c08039ad600056084130380d2e1800010020600e0346760000400813038e905d800010130400d0300b600004008136b00e031800010e40b00e0340c6
  | 6, 4, 1 => 0x4008130400c05d8000100d0302f0ac0b600013038a405c0b0c1800158210380d030576000046cc130980d0898001582104c0e07c486000045bc230380d19d8000100204c0e6c80c600004008060340c6c5800010021100d0311360005604c0e0340c6c1800008130390a0303060000404c0e034b802d8005c0210600e0340c6000560840d0302f0ad8000100204c0e3100c6
  | 6, 4, 2 => 0x4268130980d1e98000100e0340c15c0b6000040081340408039800010021382c0f40d600004008c90380d1418000109a04c260353e600004385b704c0e031800010130381f1200b6000040081c0f4cd0318000100204c0e035b66000370380d0300b465800158130380d12040600004008136d40e0358000100261c060342260000436c130340c0bd8006d02104c0e0340c6
  | 6, 4, 3 => 0x40080e0301715d80001013020a10300b60000404c0e035b902d800008370380c05d1960000408c0e030173e18001582104db80380c6000eb04c0e0340c3a9800010130347a0bc0b60000261c060340c0c180001002060200344860000404c0e0357902d8001582104c0e0340c60000204c150380d0c18000081c3240e03430600004008650180d03180000004008350340c5
  | 6, 4, 4 => 0x400813038641858000100204c0e07c6160002104c0e034612bd800008490180d08830600004008231080d049800008131f80e03430600004008134100d0498000e0130380d0883060000204c0e034480c18000100204c0e034f1600004008ce038060358006a804008160f40c6000560b4130380d1218000100204c0d04908600004008136e80e0358002f0130340c0bcee6
  | 6, 4, 5 => 0x2034120bc2b0c1800010130381f0480b60005e008136440e035800158130380d0484060000404c0e031bc02d800010024740e0347d600004009bb0180d031800008130380d2483060000404c080382202d8000100204c080384860000404c530340c02d8000100e0340c5040b600056084130381f049800010023cc360340c600004009110180d0498000100213c2c0f40c6
  | 6, 4, 6 => 0x24008130380d19d800010aa6f80e0340c600056084130384805d800010130380d031bd600004008132440d241800010024740e03412600056084130380d279800010020380c05d4160000404c0e014a402d8000100206020034126000130200e0300b0c18001780400c130380d6000041dc233fc0d031800010130540e05c0b6000040e00e034220ad8000100204c6e034226
  | 6, 4, 7 => 0x2104c180381f031800010130380d1c40b600004008130381f291800010130384805c0b60007c078131c00d0898000106c04c0e0340c6000560b4130380d0498000103804c0e0346d6000db04c0e0340c0c1800010130380d2780b60102d024130380d031c00011bf04c260340c600004008130200e1f58000100204c0e034a26000041080d0302b02d8001582104c0e034716
  | 6, 4, 8 => 0x40094e0180d031800010131100c05c0b600004008130380d30d800010130380d23c0b60000404c0e0346102d8000100204c440347a6000bc04c0e034223b98000100204c080381260007c00870034220ad8000100229c0e0343360000404c7e0381702d8000107904c0e0340b600013034a40bc0b0c1800010023ec3d0340c600056084130380d1858000119504c0e0340c6
  | 6, 4, 9 => 0x4009c20340c6158000100d2902f0ac0b600004124060341202d8000100204c0e035c16000040087904c0e05d8000100304c0e0340c6000040d00e0343302d8000100204c360344860008b010021140e035800010130380d2a40b600004008130380d7018000100204cff0341260000436c0e0340c0ad800010ff0340c0ac0b6000130380d1e80b0c1800010020581c0f41b6
  | 6, 4, 10 => 0x2104c0e1900c2bd80001002124060481760001904c0e0340c2bd800084130381f030af6000040084e04c3d035800010020d00e0cc176000045f47904c0e0358001582104c0e034a4600004008180382503180004c360340c02c30600004008130380d7118001582104c0e04817600004008130386105d8000100204c1f1202f60000204c580380d0c18001780204dc30380d6
  | 6, 4, 11 => 0x400813039c90318000100204dc80380d600004008130380d3dd800010060340c3580b600004008130400d089800010020380d6882b60000404c0e0359f02d8000100204c0e120d86000130380d030402bd8000100212406034a4600004008130380558d800010130380d2900b600004540130380d0898000100204c15039c7600004008130380d7198000100204c0e7140c6
  | 6, 4, 12 => 0x56064130380d0318000100202806030176000040080603017359800010020180d031cb60000404c0e0348202d8000b4130380d030af60000204c100340c0c18000100204c1f0482f60000400813031bc0bd8001582104c0d1202f600004268130980d121800010020583d0181260000400813038a405d800011ca04c0d03122600004008130d80d0498000100a0180d0300b6
  | 6, 4, 13 => 0x4008130346d0bd8000100204c0e20817600004008137340e035800010021240607c0c60000404c0e1900c02d8000116b04c080380c6000020340c0bc2b0c1800010130381f0300b600004268130982205d800158130380d03040600004730130380d031800010020380d088576000000103a0180d089400084130380d030116000020dc0e034224658001582104c0e1900c6
  | 6, 4, 14 => 0x204c0e0340c0c18001582104c0e034de600004008130540d051800009cf0380d0303060002104c0e030172bd800000040081c0201b50000404c0e3100c02d8000107708c0c05c2f6000020380d030570c18000101904c0e0340c60000204c0e07c480c18000100204c0e048d860000400813039811f58000109a04c260347d600004008130380d7398000100204c0e0481a6
  | 6, 4, 15 => 0x40e8130382205d800008130381f048306000bc3ac130380d031800008130380c6f030600004028030180d031800008130200e08830600002064130380d0318000100c05c2f0ac0b600004154021240d0318000100204c6a0380c6000040080d1e82f0ad80015821124060340c6000130540e0340b0c18000100212406034de600004008130380d4a98000100904c070380d6
  | 6, 5, 0 => 0x4009d00180d031800008130380d278306000130380d030ee3a98000100204c0e034896000130380d2480b0c18000100261c06034126000eb04c0e030173a98000100204c0e3bca460000204c15038170c180004c0e0344802c3060000404c0e034f102d8000100204c0e035736
  | 7, 0, 0 => 0x900204c0e0340c60000400849019d80340c70007c010130380d0480b7000042680204c0e034de7001d701002070130380d7000047580204c0e0340c7000043840204c0e7540c700004008130380d1e9d470000400813034220bc0b70005e04c0e0340c02c307000043f40204c0d0302f700004008130380d031d3700004009d204c0e0340c70007c010021382c0380d7000001f0131c00d0300b6001d10100204c0e034227
  | 7, 0, 1 => 0x560103804c0e0340c7000040081c04c7e0380d70009a008130980d03030700004008130340c0bd137010020852404c0e0340c80008b008131100d03030700004008130380d1202f700004008130380d7640c7000000100204c0d030766000040081308c0d0882f7001700107708c0e0340c7000041dc0208c0d0302f7000fe0100204c0e03433700004008e504c0e034127000040082104c0e0140c700004008130380d290907
  | 7, 0, 2 => 0x4008130380d031dc70007c008134340d03030700004008130380d031db700004008130380d031da70008b1f00204c700340c7000040081c0380d030b27000040082104c0d0882f7000562682104c0e0340c7000045f4020d00e0340c7000020844b04c0e0340c700004008130380d1d4f870000404c0e034220bc0b70005601002124060340c700004008130dc0e03433700056010130380d0300b70000204c0e1c00d088307
  | 7, 0, 3 => 0x4008130540e03430700004008130380d19c3070007c0100229c0e0340c7000ca1f00204c0e0340c70000404c0e0340c1400b70005e0100204ddf0380d7001d1008130380d0303070005e0081306c0e034307000047780204c0e0340c70007c0102c0380d0300b700002084130380d030af7001700100204c440340c700004008137740e0340c70000409c020d00e0340c7000040081c0f4060340c7000040081359c0e034de7
  | 7, 0, 4 => 0x4009e404c0e0340c700056008130380d1203070000478c0204c0e0301770000204c0d0302f02c30700004009e204c0e0340c7000043840204c7e0380d70000448c0204c0e0340c7000560102104c0e0340c7001e10100204c0e034127000000107708c0e034126000041dc020380d0482b70000204de00380d030307000040081c04c440340c7000040083d0380d0882b7001b30ec0204c0e0340c700004384130380d0880b7
  | 7, 0, 5 => 0x44b58404c0e0340c7000001f00204c7003017600004268130380d0300b70001c04c0e0340c02c3070000204c230340c0bc307001e70100204c0e0340c70000400813039e60340c700004008130dc0d0482f7000043ac130380d0300b700000010020d0260340c6000043841308c0e034227001e5010130380d0300b700004058130380d0480b7000000100204c360340c6000041dce108c0e0340c7000041dc0204c0e034d37
  | 7, 0, 6 => 0x43ac130380d030ea70000204c1b0180d030307000130380d0302f02c30700004008130dc0e034de700056010130800d0300b700004268020380d03121700004008130380d049497000000100204c4403412600000010020583d0180c60005e0100204c0e0350770005e008130380c05c307000040081303806034de70000204c0d0302f0c0ea7000040087304c0e0340b7001e81f00204c700340c70014804c0e0340c02c307
  | 7, 0, 7 => 0x40081306c0e0345070000425c0204c0e0340c70005e010db04c0e0340c7000000100204c1f0302f6000047ac0204c0d0302f7000047a8021cc130380d7000fe1582104c0e0340c70005e0100e0340c0ac0b7000043840204c440340c7000040081806c0e0340c700000010aa04c0e0340c600002084130340c0bc307000027a4130380d0303070007c0100204c0e0481770000001002070080380c6000040081377c060340c7
  | 7, 0, 8 => 0x400813039ed0340c700004008132280e0341270008b010021100d0302b700004008211cc130380d7000020f40e0340c0ac307000041dc027b00e0340c700002350130380d030307000e104c0e0340c02c3070007c008131c1d80340c700004268020d00d0302f700056010020600e0341270005608413038060340c70000404c0e6040d0300b7000040082104c100340c70000004c0e0341202c30600004008134180e0340c7
  | 7, 0, 9 => 0x4008130180d031077000000100204c0e034416000020701306c0e034307000560102104c200340c7000950109a04c260340c7000047bc0204c0e0340c70007c0100204c0e034a470007c008132e40e0340c7000040080e1c00d0882b7000040084904c0e0353e70000204c0e034120ac30700004009ec04c0e034227000041540204c0e0340c7000040080e0340c0adee700004008130382205c2f700056084130dc0e0340c7
  | 7, 0, 10 => 0xe104c0e0340c0c0ea7000040081603806034227000046cc0204c0e03433700004008130380d120307000041680204c100340c7000561f00204c700340c7001f10100204c0e0340c7000042680210c0e0340c70007c010020b00e030177000041dc0904c0e0340c70000204c0e7c00d030307000043f40204c0e7600d700000010020380d030b7600004008130340c0bc6f7000040084904c0e0347a7000950100204c0e6040c7
  | 7, 0, 11 => 0x404c0e0342202c307000047d4130380d0300b7000047d00204c0e0340c7001d1010020380d0302b70005e0100206c0e0342b7001d10100204c9f0340c700004008130382007c0c7000040094204c0e0340c70000404c0e2740d0300b700000009480380d0315b6001f30100204c0e0340c700004008130380d1f42f700004124130380c05c0b7000fe010130380d0300b70000400813035f20302f700004008130380c05c507
  | 7, 0, 12 => 0x1f9008130380d03030700095010130340c0bc0b700002520130380c05c307000041dc230380d030307000eb008130380d24830700002070130380c05c30700056084137e00e0340c700056010020380d1202b7000040080d0302f0ac0b70005e010020b00e0340c700004008131f80e034307000047ace104c0e0340c7000043ac0204c0e03017700004009f70380d0302b70008b008130380d0483070000404c0e0340c02df67
  | 7, 0, 13 => 0x2038700340c0ac307000040081604c0e034a47001fb0100204c0d0302f7000027b0130380d030307001700100204c0e03412700004008130380d030ee70000204c0e030170bc307000560100204c200301770000404c0e035630300b7000040080e0340c0ac837001d1010ac04c0e0340c700004008130380d048cf7000040700e0340c0ac0b7000041dc0204c0d0302f700004009fa04c0e0340c7000041680208c0e0340c7
  | 7, 0, 14 => 0x40083a04c0e03422700000008130381205c30600004008130380d24830700004008210340c0bc2b700004008131100d0303070000404c0e0340c02e01700004008130380d032007000000100204c0d0cc2f6000040080e0340c3e5ff7000040380d0302f0ac0b700004009fe04c0e0340c70005e010020380c05c2b7000040080e0340c0adfd700004008130380d031fc7000041dc130380d2900b7001140100204c0e0340c7
  | 7, 0, 15 => 0x404c0e034a402ca0700056008130380d030ea700004008130380d031b0700004008d40380d0302b7000043840e0340c0ac0b7000040094b04c0e0340c7000000100204c0e0301a6000bc010130340c0bc0b70000404ca10380d0880b70000204c3d0340c0c10c7000000100e034120ac0b600004008e504c3d0380c70000001002338130380d6000020580e0180d030307000040094804c0e034127000040081c06cd10380d7
  | 7, 1, 0 => 0x4008130384203467700004008130382205c307001d10100204c0e0347a700004008130389d0301770000480c0204c0e0340c700004008130380d3c60170017d008130340c0bc30700002538130380d030307000fe0100204c0e030177000040091104c0d0302f7000560082104c0e0340c7000040081c06c0e0342b7000048080204c0e0340c700000008130380d290306000044380204c0e034717000000100204c0e030d86
  | 7, 1, 1 => 0x20e8130380d03030700004058130f40e0300b70000404c0d0302f4880b7000000100204c0d3782f600056008130380d048307000fe1f00204c700340c70008b010020380d0482b7000045f4021cc130380d7002040100204c0e0342270005e010020d00e0340c7000000100204c4a0380d60005e0100207013038057000040081321c0e034227000047ac0204d040340c700004528130380d0300b7000040081604c3d3340c7
  | 7, 1, 2 => 0xeb0082104c0e0340c70000400813494870380d700004008132500e0340c7000046cc130380d0300b7000041dc0208c0e034227000132840e0340c02c30700004008130380d0300b7000040081303963030177000040081303a060340c700004008130380d1f4307000040083804c0e0340c7001e8010e404c0e0340c7000040081c0380c05c2b70005e0100204dd80342f7000eb008130380d030ea700004008130380d04a057
  | 7, 1, 3 => 0x560082104c200340c70000404c0e034a42b40b700004008130380d030ea700004008130340c0bcaf7000047a80204c0e0340c7002070100204c0e0340c7001d10b40204c0e0340c7000040090f0380d0306f7000001582104c0d0302f600004008130380d0311f700004008130380d08814700000010020600e07c0c60000400813034120bd857000040080e030170bc2b700004008130380d089137000040084b04c0d0302f7
  | 7, 1, 4 => 0x7c010023ec0e0340c70020c010130380d0300b70009a008130380d04830700004008130380d03119700004008162cc0e0340c700004008340380d030cf7000040082104c0e0340c700004008130380d82c0c7000130380d0300b0c15b700004384130380d1e80b700004828130380d0300b7000eb008130380d048307002090100204c0d0302f7000040095704c0e0340c700000010020381205c2b600004008130380d032087
  | 7, 1, 5 => 0x47280204c0d0302f70005608413038200340c700000010020380d2902b600000010130340c0bc0b60000404c0d2900c0bc0b70007c0100204c0e07c0c7000041dc0208c420340c70000204c0e0342202c307000fd008130380d0303070009501002828130380c7000045bc0204c0e034677000040380d0302b02c3070000404c0e1c00d0480b700204008130380d030307000048347708c0e0340c70000204c870380d030307
  | 7, 1, 6 => 0x2110100204c0e0340c70000204c0e0340c0503070000204c0e6040d0483070000204c0e0340c44c307000130380d0304002c30700004008138400e0340c700004008130800d0300b70000204c230380d088307000040081383c0e0340c7000046cc0210c0e0340c7000040081303844034227000040094a04c0e030177000045f4020340c0bc2b7000950100204c150380d70000404c0e2ec0d0300b70000404c0e8380d0300b7
  | 7, 1, 7 => 0x4008130380d032147000000100204c0e035756002090100204c0e3d40c70000484c0204c0e0340c7000040081303a120340c700000010020d00e03412600004008130600e03422700002084130380d08830700056010020380d0482b70000404c0e034a40ac0b7000040082104db80380c70000404c0e0340c02cf870000400813030170bd22700004384130380d030af70000204c0e034220c0ea700004008130200e034227
  | 7, 1, 8 => 0x400a1604c0e0340c7000040096004c0e0340c700004268020d00e0342270005609c0204c0e0340c7000040082104c200340c70008b0100204c0d0302f70000404c0e0340c6140b7000042840e0340c0ac0b7000042b013038260340c70000404c0e0800d0300b700004008160380d030f9700004384020d00e0340c7000ae0100204c0e034a47002150100204c0e0340c7000047ac0204c0e03422700004268020380d030837
  | 7, 1, 9 => 0x21b010d404c0e0340c700002868130380d0303070000204c0e1100d03030700004008130380d0886f7000046280204c0e0340c70000204c370380d0483070000204c0e030170c15b700004008132840e0341270008b010020dc440340c70000204c0e0180d048307000040081303a190340c700004008136300e03422700004008132840d030a070000204c0e0340c8603070008b010130380d2900b700004008130380d37a177
  | 7, 1, 10 => 0x21b0100204c0e4280c700004008138840e0340c7001e80100204c0d0302f7000040080e0340c0ae2070007c0100204c0e03433700004008134780e03412700204010020380d0302b700004008ac04c0e0361f700004008136440e0340c700004268020380d0482b70000204c080380d0303070021e008130380d0303070021d0100204c0e0340c7000040080e030170ac30700004008130387004817700004870130380d0300b7
  | 7, 1, 11 => 0x40081303870034a470008b0083706c0e0340c70000400813038260347a70000404c0e0340c2400b700095010130380d0880b7000045280e0340c02d497000041dd6f08c0e0340c7000040081604d1e0380c700000008130381f030306001eb008130380d0303070000001013038a405c0b60000404dbe0380d0300b700004008130380d0495b70000478c0204c0d0302f70000400a221cc130380d70000204c180380d030307
  | 7, 1, 12 => 0x4320130380d0300b70005e008130340c0bc3070000204d8c0380d030307000040080e0340c0502b70000404c0e0980c05c0b700004058230380d0300b70007c0100204e240340c7000040700e0180d0300b7000560100204c990340c70000404c1b0380c05c0b700004008130380d2922370008b0100204c0e3d40c70009a008340380d030307000950100204c7e0380d700004008130380c05cf8700004008130b03d0340c7
  | 7, 1, 13 => 0x4008180380d030af7000bc010130380d0880b70005e010021cc130380d700004008130380d088a0700004008340380d030307000048980204c0e0340c7002250100204c0e0340c700000158210600e0340c60000404c0e7600d2900b700004268132280e0340c700004008130380c05d85700004008130380d0484070000400813038200301770000204c0e0340c0c06f70000400813038050302f70000409c0204c0e0340c7
  | 7, 1, 14 => 0xfe09c0204c0e0340c7000ca010130380d0300b7000040091104c0e0342270007c01002138130380d700004008130380d031a270008b0100204c0d031087000043202104c0e0340c7000041dc0204c420340c700056010130380d2900b700000010021300e0340c60007c0100204c0e034de70008b010020380d031137000560100204c0d0302f70000404c0e89c0d0300b7000950100204c440340c7000040096e04c0e0340c7
  | 7, 1, 15 => 0x45f40204c200340c70000400813434260340c700000010180380d0300b6000000100261c060340c6000561f02104c0e0340c70020422c020dc0e0340c7000043840204c0d0882f7000040080e0340c0ae2b700004124130340c0bc0b700004008130340c0bc50700004008130380d8a80c700077008130380d0303070000404c0e8a40d0300b700004008130380d0322870005e01002024130380d70009504c0e0340c02c307
  | 7, 2, 0 => 0x400813034220be05700002520130340c0bc307000040081c038060301770008b010020dc0e03412700002070130340c0bc3070000400813038420341270000404c0e0341202cee700004008130380d0322e7000020380d0302b0c1197000043ac0204c0d0302f7000040081604c0d0482f700000008130380d0cc306000048b4130380d0300b7000040080e8b00d0302b700004008130f4150340c70000400813228060340c7
  | 7, 2, 1 => 0x2444130380d03030700004008130380d088af700004834028c80e0340c70005e010020340c0bc2b7000048c40204c0e0340c70007c010130380d0300b7000040082104c0e034717000001582104c0e034226000043200204c0e030177000040081604c0e034de70102d0081c04c0e0340c800004008130380d0312970000400a3004c0e0340c7000bc04c0e0340c02c30700004008130380d0322f70000204c0e0340c280307
  | 7, 2, 2 => 0x4008138d40e0340c70003b008130f40e0340c70008b0100204c0e03516700004008e404c0e0340c7000e1008130340c0bc307000040081e04c0e03412700004008130380d032347000560841604c0e0340c7000048cc0204c0e0340c70000404cb90380d0300b700004008136040d0302f700004008130380d23c0b700004008ac04c0e0347d70000000813034120bc306000040080e0340c0ac6f700004008130380d048f97
  | 7, 2, 3 => 0xfe0100204c0d0302f70000204c0d0302f8143070000425c0204c3d0340c7000041dc0204cff0340c70005e00813039d80343070000400813039d5031d47000040081303a360340c7000000103804c0e03422600000008130380d378306000ca0100204c0e030177001d7008132e40e0340c7000046840204c0e0340c700004008130380503030700004008130380d048d67000040081c038cd0340c7000040b40204c0e034127
  | 7, 2, 4 => 0x1d70100204c3d0340c70000400813034220bc307000047d40204c0d0302f7000048b40204c0e030177000041dc0204c0e1500c700056010e104c200340c700004009480380d031197000045bc0204c0e034127000028e4130380d030307000563ac130380d03030700000010020600e030176000048e0130380d0300b70000400a3704c0e034127000000100212406034226178040082104c1b0380d8000040084904c0c05c2f7
  | 7, 2, 5 => 0x40081c0340c0bc2b700004008130380d0323a70000404cc90380d0300b70000404c370380d2900b700209008130380d030307000040098004c0e0340c700004168020700e0340c700000010020380d0cc2b60000404c0e0180d2900b70000204c0e0340c0c0af7000040080304c0e0340c70000400a2204c0e0340c70000404c0e0340c02c867000040081e0b00e0340c700004610130380d0300b700004008130206b0380c7
  | 7, 2, 6 => 0x40858404c0e0340c7000000100204c200344860000404c3d0180d0300b700004008130380d0323d700000010131080d0300b600004008130380d8f00c70000204cd10380d0303070000404c0e0340c2c80b700004008136300e0347a7010020841306c060340c800004008130387007c0c70000400818039d80340c70023b0100204c0e0340c70000400813035630302f70000404c230380d0480b700004008ac04c0e034127
  | 7, 2, 7 => 0x1002034120bc2b60000425c0204c700340c70000404cb60380d0300b70005e0100204c1b7c00d700000008490180d03030600056010020600e0340c7000049000204c0e0340c7000bc0100204c0e03412700004008132e40e0301770000400a3f04c0e0340c700004084130380d0480b70000004c0e0340c02c306000130380d2900c02c30700004008130340c0be017000048f80204c0e0340c700004008130380d290ee7
  | 7, 2, 8 => 0x41dc0204c0e0347a70000400a3804c0e03017700004008131f8290380d7001e8010024740e0340c70000400a4304c0e0340c7001e80100204c0e0342270000461c130380d0300b7000041dc0204c0e0353e7001aa010020580e0340c700004008130380d03242700004008130f426034227010020841c04c1b0380d800004384020340c0bc2b7000040084904c0e0346770000404e410380d0300b7000040081370c0e0340c7
  | 7, 2, 9 => 0x42680204ca10340c700004008130381205c0b7000001f00204c70034226000040084b0380d0302b700004008130f40d0482f7000040081303a450340c70008b008130380d030307000041dc130380c05c0b7000ca0082104c0e0340c7000040094a04c0d0302f700000010130200e0300b6000040080d0302f8142b700004008139100e0340c70008b0100204c420340c700056010130381f0300b70000478c0204c0e034227
  | 7, 2, 10 => 0x204c3d06c0d030307000046cc0204c0d0302f7001700100204c0e0340c70005601002060200340c7000043840204e240380c700209010020380d0302b70007c0081604c700340c70000400821918130380d7000560102104c0e07c0c700004008130380d030cf7000040081308c0e048177000045f4022100e0340c700004008133240e030177000040081604c3d0302f700004528130380d2900b700004268020600e0340c7
  | 7, 2, 11 => 0x1e3008130380d0303070100208416038060340c800095010020d00e0340c7000241dc0204c0e0340c7000040094804c0e0340c7001e8008130380d0303070000400813038c40314c7000040082104c0e0481770000478c0204c420340c70008b0100212c0e0340c700004008130380d2900b70000001002114130380d60000204c3d0980d0303070000404c0e0301702ca070005e0100204c200340c7000000100204c42030176
  | 7, 2, 12 => 0x1d7010023ec0e0340c70000400a4904c0e0340c700004008130f40d0310770005e0100204d100380d7000049200204c0e0340c70007c010020b00e0342270020c0100204c0d0302f700000010db04c0e0340c600056010130380d0304070000204c0d0302f0c15b7000043840204c0d1e82f7000043200204c0e034c770000400a0a04c0d0302f7000040084904c0e034487000040081308c0e034a4700004008130380d032477
  | 7, 2, 13 => 0x1013034a40bc0b6000560100204c420340c70024c0100204c0e0340c70000400813284060340c70000292c130380d030307000040081303a4a0340c7000043ac0204c0e034227000fe010020600e0340c700004008130380d208ee70005e0100204c0e031bc7000040082104c0e034a47000040098704c0e03017700004124130380d0880b7000040080d0302f0ac3070000400813109d80340c70005e008130380d58c307
  | 7, 2, 14 => 0x4008130340c0be4e70000400813039810342270000404c0e7540d2900b700004008130380d049d4700004008130200e7600c70020922c020dc0e0340c700004008137540d0302f70000204c0e034220bc307000560100204c20034227000049340204c0e0340c70008b0100204c0e1500c700004008130340c0bcf8700056008130380d0303070000404c0e0340c02cba700002520130380d088307000ae010130380d0300b7
  | 7, 2, 15 => 0x424c1c04c0e0340c7000040081c04d100380d7000000100204c2003412600000010130380d1e80b60008b01002058440340c70000404c2c0380d0300b70005e01002490130380d70000204c0e0340c93c3070000400873490130380d7000040083d0980d0302b7000e1008130380d088307000564382104c0e0340c70004904c0e0340c02c3070000204c0e0340c140307000040083d06c0d0302b700004268130380d0cc0b7
  | 7, 3, 0 => 0x4008139440e0340c7000040084904c0e088177000fe0100204c0e03422700004008130200e0301a700004008430f40e0340c7010020841321c0e0340c800004008130380d1e82b7000040081303a19034a47000000100204c5c0340c6000c10100204c0e034de700004008130380d0325070007c010e404c0e0340c7000043840204c200340c7000eb008130380d030307000560100204c080380c700002058130380d048307
  | 7, 3, 1 => 0x4438130380d0300b70000400a5304c0e0340c700004008130380d031087000560102d04c0e0340c700056008130800d030307000001f0021c00d0302b60000400a5206c0e0340c700004870130380d2900b7001aa0100204c0e0341270000435013038260340c70000404c0e030170ac0b7001e1010022040e0340c7001d10100204c0e0344870000404e320380d0300b700004008130380d2080b7000043840204c530340c7
  | 7, 3, 2 => 0x40080e036590302b70000404c0e034a42400b700004008130380d032587000560082104c0e07c0c700004008130380d0325770000438413039d50300b700004008139580e0340c7000040080e0340c0ae5570008b0100204c0e0347a7000950100204c0d0882f70000204e540380d0303070007c010020380d0482b7000040084904c0e0347d7000002f0130380d030ee600004008130380d03030700004008130340c815857
  | 7, 3, 3 => 0x404c150380d0300b7000000100204c580380d600004008130380d08a017000040080e034220bc2b700004008130380d0325c7000045f40204c0e034a4700004008130380d031937000560100204c0e1500c7000000100207013038056000040081396c0e0340c70007c09c0204c0e0340c70000404c0e0340c02d4c7000560100204c9f0340c70008b010130380c05c0b7000049680204c0e0340c7000040581c0380d0300b7
  | 7, 3, 4 => 0x4008130381f0300b700004978130380d0300b700004008139740d0302f7001f5008130380d0303070000478c0204c0e0353e70000404c340380d0300b700056008130380d03040700056010ac04c0e0340c700004008130b00e03017700002124130380c05c3070000400813038640340c7000fe008130380d03030700004008130d80d030af7000042680204c0e0cc177000041dc0204d5d0340c7000042681e04c0e0340c7
  | 7, 3, 5 => 0x40081306c0e0354c7001700100204c0e0346d7000020700e0340c0ac30700004008138c80e0301770005625c2104c0e0340c7000040081308c0e07c0c700004008160701b0380d700004008130800d03030700095008130340c0bc307000ca0100204c0d0302f70005e01002028130380d7000040080e9800d0302b70005e010022100e0340c7000bc008130380d030af700004008130380d0325f700004008132840e0340c7
  | 7, 3, 6 => 0x40081303826034677000040082104c0e07c0c70000400a6204c0e034127000044b40204c0e034d37000020380d0302f0ac307000040084b038060340c700056010020800d0302b7000048b40204c0d0302f7000040094a04c0e034227001e7010130380d0300b700000010020600d0302f60020c0100204c0e035167000025200e0340c0ac307000000100204c0e035a26000040081303a610340c700004008130380c05e237
  | 7, 3, 7 => 0x1d10100204c0e0347d7000040080d0302f0acf9700004008130380c05d4c7000046cc0204c0e03422700004384022ac0e0340c7000560100204c0e0347a7000040087304c0e034a67000fe0101e04c0e0340c70000400813038c40340c70000404c0e0341202d497000000100204c3d0540d60008b010020580e034127000045bc0208c0e0340c7000040081604c3d038227000040080a04c9d0340c70000400813034220bd227
  | 7, 3, 8 => 0x204c0e034220c15b700004008130380d9900c7000042680204c0d0312270000400a0a04c0e03422700004008132e40d0302f700004008130380d03263700004008130d00e030177000560100204c0e034897001d7010130380d0300b700004008130380d03040700004009ec0580e0340c700004008130540e03017700056010130380c05c0b7000040093d04c0e0340c70000425c130380d0300b7000001f00204c870340c6
  | 7, 3, 9 => 0x560102104c0e030177000040080e0340c0acb7700004508130380d0300b700004008130380d0326670021b0100204c0e0140c7000000100204c0e034e96000040081321c260340c7002650100204c0e0340c700004008130380d0cc0b7000042680204c260341270008b0100204c4403412700002528130380d030307000049780204c0e030177000041dc9a04c260340c7000fe010020380d0302b70000404c7e0380d0300b7
  | 7, 3, 10 => 0x1d10100204c0e0341270000400a6a04c0e0340c70000400813038260344870008b0100204d980340c7000049a40204c0e0340c7000560100204c0d030767001b3008130380d03030700004008130380d03268700095010020340c0bc2b70000499c0204c0e0340c70008b268020dc0e0340c7000000109a04c26034336000560b40204c0e0340c700002058130f40e0303070007c010130f40d0300b70000204c0d0302f488307
  | 7, 3, 11 => 0xe1008130380d1e830700004008130380d03188700002828130380d030307000041dc2306c0e0340c70000400813039d503422700004058130380d2900b70000404c0e0980d0880b70000404c0e0340c02cee70000400813034120bc0b7000040081301c060340c700004008130380d088f8700004008130980d030147000041dc130340c0bc0b7000040082104c0e034337000040098404c0d0302f7000041dc0208c0e034677
  | 7, 3, 12 => 0x400a6c04c0e0340c700000008130340c0bc306000040081c04c070380d7000560100204c360340c70000404c0e034120bc0b700004008130380d291497001d70100204c0e03017700004008130380d0326b700004008130380d3780b700004390130f40e0340c700004008130380d089857001e10100204c3d0340c70000404e240380d0300b7000040081308c0d0482f70000425c0204c0e030177000044b40204c0d0302f7
  | 7, 3, 13 => 0x4008130201b0340c7000562f00204c0e0340c70000400813038060347a700056084130380d0300b700056010130380d031d4700004008130380d0327070000004c0e034a402c30600004008131f80e03017700004084130382603422700004008130380d0326f70026e0100204c0e0340c7000040087904c0e0340c70007c010131c00d0300b7000040081308c0e034de700004008130380d0326d7000040082104c0d0482f7
  | 7, 3, 14 => 0x4008130380d1840c700004008136f80e034227000560100204c1f0302f70000204c0e7540d0303070000404c370380c05c0b700013038260340c02c3070000404c0e0180c05c0b7000560841308c0e0340c70000404ddf0380d0300b7000040082104c0e034de70000204c0e0340c3e030700004008130dc0e0347a70005e0100204c0e034a4700004384130380d0480b7000040094a0380d0302b7000040900204c0e0340c7
  | 7, 3, 15 => 0x404c0e0340c02d1f70008b010020583d0380c700004008133fc0e0340c700004008490180d0300b7000040081303826088177000049cc0204c0e0340c700004008130380c05cee70000404c0e8180d0300b7000040e0130380d0300b70007c0100243c0e0340c70110e00813038060340c8000049c80204c0e0340c7000041dc0204c0c05c2f70000204c0e0340c61430700004008134e00e0340c70000400a7104c0e0340c7
  | 7, 4, 0 => 0x41dc0204d2f0340c70000204dbe0380d030307000040081c04c0e034a470000400821124060340c7000bc0100204c0e0340c70000400813434060340c70000404c0e0340c02d19700004084130380d0300b7000040084904c0e0140c70007c0100204c7003017700004008130381205c2f70000400813038260347d70000404c0e0340c02cea70007c010020600e0340c7002040100204c440340c70002d008130dc0e0340c7
  | 7, 4, 1 => 0x25200e0180d03030700000010020600e0342260000204c0e0980c05c30700004528130380c05c0b7000040084904c0d0882f70008b0109a04c260340c700004084130380d030ea700004008130380d2902f7000042680204c0e03441700004008133fc0d030f87000049d00204c0e0340c700004008160380603412700095008130380d088307000ca0100204c0e034227000560082104c0e03017700000010020340c0bc2b6
  | 7, 4, 2 => 0x40083804c0e030177000043840204c0e034a47000049dc130380d0300b7000046cc0204c0e0347a700004009a804c0e0340c700004038260340c0ac0b700004008130600e03448700000008370380d0311960000406c0e0340c0ac0b70000204c0e036760303070000400911058060340c700000010230380d030f86000040080e0340c0acf87000950100204c200340c7000049d40204c0e0340c70000404c0e0341202c307
  | 7, 4, 3 => 0x2084130380d030ee70000204c0e0340c0c278700004008130380c05cea700004858130380d0300b7000040080a070060340c7000ca008130380d0303070000478c9a04c260340c7000040083a04c0e034127000000100204c0d0311a60008b010130340c0bc0b7000560100204c0e030d87000000109a04c2603017600004009480380d0315b7000ae010130380d2900b70005e01013038050300b70008b0081612c0e0340c7
  | 7, 4, 4 => 0x22d008130380d030307000000100204c0d1e82f6000044b4026300e0340c70000204c0e0367b030307000bc01013039d50340c7000565f42104c0e0340c700004008139e80e0340c7000049e40204c0e0340c700000008180380d03030600004008130380c05d19700002124130340c0bc307000042680204c0d0cc2f70000404ca10380d0480b70000400813020680380c70000404c0e8640d0300b70007c008131c00d0300b7
  | 7, 4, 5 => 0x2040100204c0e034127000560109a04c260340c700056010020600e07c0c7000040081b0380c05c2b7000040081321c0e03412700004008130340c0be23700004008130381205c307000041dc0204c0e0344870000400a3804c0e0342270007c0082104c700340c70005e010023ec0e0340c70000001013030170bc0b60000400a7d04c0e0340c700000010020b03d0340c60000426813099d80340c70027c008130380d030307
  | 7, 4, 6 => 0x409c130380d0300b70000404dd80340c0bc0b7000045f402124060340c7000566a80204c0e0340c7000041dc0204c7e0380d7000049dc0204c0e030177000040380d0302b44c0b700004a080204c0e0340c700004008130380d0328170000400813a000e0340c7000041dc130380d0880b7000044380204c0d0302f70000400a7f04c0e0340c700004008130380d0327e7000040098404c0e034227000040080e0980c05c2b7
  | 7, 4, 7 => 0x41dc0204c440340c700000010020b0700340c600004008d404c0e0140c7000040081604c0e03014700095010022ac0e0340c700056010130340c0bc0b70000400a8404c0e0340c700004008130380d031b170000404c0e0342202ca07000000100204c4203422600004008130380d04814700004008130340c0bd4c70008b0100204c0c05c2f70000400813a0c0e0340c700004008130380d2903070000204cb90380d030307
  | 7, 4, 8 => 0x5e0100204c0e3100c700004008130380d032867001700100204c0e07c0c70007704c0e0340c02c3070000400813039f00140c700002610130380d03030700004008130d80e0340c7000040083406c0e0340c700004168021240e0340c700000010130540e0340b600000010130380d19c0b6000041dc131080d0300b700004008132d80e034227000040081604c420340c7000028e0130380d0303070000404c0ea140d0300b7
  | 7, 4, 9 => 0x4008130200e03412700004268130340c0bc0b7000041dc0204c0e088177000000100204c080382260000204c230380d048307000040081303844034127000560100204c0e07c2270021b0100204c200340c70000448c0204c0d0302f7000560102104c0d0302f700004008132840e034a4700004008130380d032877000040094a0dc0e0340c7000044b40204c420340c7000040098704c0e0342270000204c0e0341202c307
  | 7, 4, 10 => 0x4008130600e03412700002084130380d04830700004008130380d120af700004009112d80e0340c70000425c0204c960340c7000000100204c0e031bc600004008180f40e0340c700004008130f4a10340c7000001582104c0e03448600004008130380d1d40c700056010d404c0e0340c7000130380d0300b28030700004008130381f0302f7000040080e030170ad13700000008131080d0303060000204c0e034120c0ea7
  | 7, 4, 11 => 0x7c5f40204c700340c700004008130380d0328b70000425c0204c0d0302f700004a280204c0e0340c700004008b90380d0302b700004008130380d2080c7000040081303a890340c7000041dc0204c0e0347d7000560100204c0e4280c700004a200204c0e0340c70000204cb60380d0303070005e0101c04c0e0340b7000040086504c0e0340c7000047ac0204c0e03412700095010130380d1f40b70000409c0204c0e030177
  | 7, 4, 12 => 0x8130200e030306000000114a0380d03149600004008130380da300c7000000100204c1503817600004008130380d0486f7000041dc0204c4203017700056008130381f03030700000010130380d1200b600209010023240e0340c700004008136300e0341270000261c130380d0303070005e0100204c1b0180d7000560100204c0c05c2f70003b3840204c0e0340c700004268020d00e034127000045d80204c0e0340c7
  | 7, 4, 13 => 0x95010130380d0480b70000404c370340c0bc0b70000400813038260140c7000040081303981032017002090100204c440340c70000400813039d80354c7000950100204c0e034a9700004009840380d0302b700000010131f80e0340b600004008130380d032907000040081303a8f034de70000204c0e0340c0c28e70028d008130380d03030700077008130380c05c3070000478c0204c0e03467700004008130380d0cccf7
  | 7, 4, 14 => 0x560100204c0e0346770008b010130380d0880b70005e010020701303817700004008130340c0bcee7000040380d0302b02ca0700000010131100d0300b60008b0103804c0e03422700000010021080d0302b60008b0100204c0e034487000040091d0f40e0340c7000561782104c0e0340c7000040082c0380d0306f7000130380d0300b0c0af700004008130540e7600d7000560100204d2f0340c7000042680204c0c05c2f7
  | 7, 4, 15 => 0x560082104c0d0302f70008b0100204c440340c700000010130382205c0b600004008130380d032917000040091104c0e03412700004008132c40e0340c70005e01002124060340c700004008d4070130380d70008b010020380d030b2700002124130380d088307000bc010130380d0480b700004008130381f03030700004008134943d0380d70000404c0e034a402cee70008b0100204c7e0380d7000560100204c150380d7
  | 7, 5, 0 => 0x1780204cb90380d6000044380204c0e0342270008b04c0e0340c02c307000560841c04c0e0340c7000040094a0380d030f8700004008130380d032927000040081377c0d0302f7010020841604c3d0380c8000042680204c0e034677000043840204c0d0482f700004008130380d3782f700004024130380d0300b7000000100204c7e038176000046cc9a04c260340c700004008130380d031ee700000010021e4130380d6
  | 7, 5, 1 => 0x100204c44030176000040840904c0e0340c700004008137dc0e0340c70021b010022100e0340c7000040083804c0d0302f70009a008130380d0cc307000000100204c0e0346160000400813034120be05700056084130380d0302f7000040081e04c3d0340c7000043840204c0e034de700004268132840d0300b700004009bb04c0e0340c70007c0100204d0d0340c700000010130380d1f40b600004008130dc0c05c2f7
  | 7, 5, 2 => 0x4520130380d0300b700004008130380d0308370000004c0e0301702c30600056010130380d0880b7000563842104c0e0340c700004008130380d048af7000950100204c0e034a47000001582104c0e03412600000008130380d1e830600004008130380da540c700004008130380d0329470008b0100204c0e08817700004008130380d03293700004008130340c0bc0b700004008130380c05d49700004008131f80e7600d7
  | 7, 5, 3 => 0x4084130380d2900b700000010020d00e0343360000204d0d0340c0c10c70010e008130380d030307000040082104c0d0302f7000049780204c0e0342270000400813111d80340c7000000100204c0e034a96000040081303a960340c700004008130d00e0342270000204c0e0340c88c3070000204e320380d0303070008b0100204c0e0347d70000404c230380d2900b700004008130340c0bcea7000560100204c7e0380d7
  | 7, 5, 4 => 0x8b008130380c05c307000041680204c0d0302f70000404ca10180d0300b70000438402124060340c7001d10100204c200340c7000560100204c440340c700004008130380d58d4c7000040081e04c700340c700000010021240603412600013039d80340c02c30700004008130380d0329770007c1780204c700340c7000560102104c0e034227000bc0100204c0e034a47000040080904c0e0301770000404c0e0348202cee7
  | 7, 5, 5 => 0x4008130380d0329870000404dd50340c0bc0b70005e0100204c050302f700004008130380d378307001340100204c080380c7000049dc0204c0d0302f70000404c0e0340c8140b700004384130380d030ea70000204c150380d0303070005604c0e0340c02c3070008b0100e0340c0ac0b7001e80100204c0e0347d7000560100204c200344870000204c0e035d9030307000043a00204c0e0340c70000400813034120bc307
  | 7, 5, 6 => 0x56084130380d030307001e80081321c0e0340c70020c010026f80e0340c7000047e40204c0e0340c70000400813a640e0340c7000040094804c0e030177000560100204c0e088177000043ac0204c0e0349270000404c0d0302f6140b70000400813038a405c0b70025e008130380d0303070000425c0204c0e03422700004268020380d0cc2b70000204c0e0340c0c1dc70000204c340380d03030700004008130f4070340c7
  | 7, 5, 7 => 0x7c0100204c3d034227000041dc0204c0e0140c7001e80100204c0e03412700004008130dc0e034487000040081604c3d06c0c70000400a9a04c0e0340c700004008130180d0301470021b8b40204c0e0340c70000404e510380d0300b700004008130380603448700004008160389d0340c700004008130f426034127000560100204c0e0347d70000404c0e8640d2900b7000eb04c0e0340c02c307000fe0100204c0e034487
  | 7, 5, 8 => 0x8b010020380c05c2b700013039810340c02c30700004008130380d3c40c7000001f00204c7003412600004008490180d03030700097008130380d030307000041dc0204c0e034e97000046cc0204c260340c70000404c0e0340c02c3070000404c370380d0880b7000043f402070130380d700004008130540e0343c7000eb04c0e0340c0c0ea70000404c0e0180d0880b70000478c0204c0e034127000040081604c3d0980c7
  | 7, 5, 9 => 0x950081303981030307001e8010020b00e0340c700004008132440e0340c70000404e5b0380d0300b700004008130380d0329e700004008130380d088ee70000204c0ea740d03030700004a700204c0e0340c70007c3840204c700340c7000040094e04c0e0340c700004008130380c05e057000047ac9a04c0e0340c7000040081303a9b0340c7000000100204c0e034a46000041dc0204c0d0882f700056008130380c05c307
  | 7, 5, 10 => 0x10020180d030d66000560082104c0e034227000130dc0e0340c02c307000eb008130380c05c3070007c0100204c7003422700013038060340c02c307001d10100204c0e0349e7000001f0020b0700340c60007c008130f40d03030700004008130380d0329f70000400813030170bd857000040098604c0d0302f700004008138900e0342270000204c7e0380d030307000045f4130380d2900b70000409c0204c0d0302f7
  | 7, 5, 11 => 0x4008130380d0315c7002040100204c0e0340c700002520130380d048307000040081306c0d0318570000204e240380d0303070000404c0e0340c02d5b7000043ac0204c0e03412700004008130dc0e08817700056084130380d0304070000001002028060340c60000400813038060881770000204c0e0340c3b8307000130380d58c0c02c3070000404d100380d0300b700077008130340c0bc30700004124130380d0480b7
  | 7, 5, 12 => 0x100204c0e0348260000001013038050300b6000e1008130380d04830700004008130380d088ea7000040087e0380d0302b70000400813039810341270000404c0e0340c1000b700004008e504c0d0302f7000000109a04c26034226000950100204c0d1f42f70007c008131c00d03030700004008130dc0e0347d7002090100204c0e0140c700056010e104c0d0302f70000400813038060347d7000040083804c0e034227
  | 7, 5, 13 => 0x204c0e58c0c05c307000020e0130380d03030700004008134400e0301770000001013034220bc0b6000040084904c0e04817700004008131080d0300b700004008130380d0316170000404c0e0340c100ea7000000100204c0d1202f60007c010020f40d0302b70000204c370380c05c30700265010130380d0300b700004008130380d1f60170000204c0e0180c05c307000042681604c260340c70000204ddf0380d030307
  | 7, 5, 14 => 0x40082104c420340c70000204c0e0340c0c0ea7000040084904c0e034a4700004008130380d0322b7000950100204c0d0482f70000400813a800e0340c70000400a1a04c0e0340c70008b0100204c0e0140c700114010020380d0302b700004058130340c0bc0b700000268130980d03030600004008130380c05d5b7000040090f04c0e0340c7000000107708c0d0302f6000041dc020340c0bc2b70000204c0e0340c02c307
  | 7, 5, 15 => 0x100204c0e1900c600004008130380d04a01700004008130380c05c40700004008130200e0300b7000040080e034120bc2b70008b0100204c0d0882f700004a840204c0e0340c700000084130380d030af6000950100204c0e034de70008b0084b04c0e0340c700002084130380d0303070000204c0e0340c100ee70000400c1c04c0e0340c70000404c0e7540d0880b7000043ac130380d030af7000041dc230380d030f87
  | 7, 6, 0 => 0x4028130380d0300b700277008130380d030307000000100204c2205c2f6000040082104c080380c70005e010130380d2900b7000045280e0340c0ac0b70000404c0e0340c3580b7000562f0130380d0300b700004009df0380d0302b7000040b4130380d0300b7000562542104c0e0340c70021b0100204c0e07c0c7000bc010130380d030ee70000004c0d0302f02c3060000404c0e0340c3e40b70007c010021c00d0302b7
  | 7, 6, 1 => 0x404c0e0301702cee7000040081604c3d038127000000100204c0e3100c60000400813034120bd227000000100204c0d1f42f600004008db04c0e0340c7002a20100204c0e0340c70008b008130340c0bc30700004008380380d0302b70000404c0e0348f0300b700004008160380d031ff70000204c0e8480d03030700013039d50340c02c307000040080a124060340c70005e0081303805030307000040080904c0d0302f7
  | 7, 6, 2 => 0x4008130380c05cf97010270081604c0e0340c80000400813034a40bc0b70005e0081306cb90380d700004008130380d032a47000044380204c0e7600c7000042b0130380d0300b7000044600204c150380d7000049780204c0e03554700004008130380d032a37000046cc0204c0e034127000fe010020d00e0340c70000409c0204c0e0342270007c0100204c0e034677000560100204c0e0140c70009501002124060340c7
  | 7, 6, 3 => 0x40380d0302b02cf87000040080a04c0e03017700077008130380d08830700004008130380c05cd67000000100d0302f0ac0b60005e0100204c3d06c0d7002a5010130380d0300b70000204c0e034120c15b700004070130380d2900b7000bc010130380d0300b7000040094804c0d0302f700004008130380d031cb7000950100204c0e034f17000043840904c0e0340c70000000813030170bc306000560100204c0d0882f7
  | 7, 6, 4 => 0x4aa00204c0e0340c700004008130380d290de70000404c3d0340c0bc0b700004384130380d2900b7000000103a04c0e034226000042680204c0d0882f700004a9c0204c0e0340c700004008130380d1e80b7000bc0102104c0e0340c7000049dc020380d0302b700027008130380d0303070000404c2301c0e0340c700004a980204c0e0340c70000204dd80340c0bc30700004008131ac0e0340c70007c0081e04c700340c7
  | 7, 6, 5 => 0x1582104c0e0340c60007c2540204c700340c700004008130380d049857000040082104c0e0347a7000040084904c0e07c0c700000008130540e03430600000010020b00d0302f6000045f40204c080380c70000400a3904c0e0340c700056010eb04c0e0340c70000400813039d5034127002a90100204c0e0340c700004008136f80e0347d700056008130340c0bc3070008b010020340c0bc2b700056010e104c0e034227
  | 7, 6, 6 => 0x400813038060140c70000204c0eab40d0303070000001002030170bc2b60021b1582104c0e0340c700004ab00204c0e0340c700004008130544a0380d70000204d0d0980d030307000bc0100204c0e03017700004084130380c05c0b700004008130380d030af70008b008370380d031197000bc008130380d030ee700004aac0204c0e0340c700004aa80204c0e0340c70002104c0e0340c02cee700004008130380d2b40c7
  | 7, 6, 7 => 0x4008130340c0bc30700004009d80340c0bc2b7000040081604c7e0380d70000404c0e0340c02e81700004058130380d0880b700095008130380d1f430700004008136f80e03412700004ab80204c0e0340c7000560100204c0e034b8700000010130380d0300b600056384130380d030307000003ac130380d030ea60009a008130340c0bc30700004008130dc0e0140c7000049dc1301c0e0340c7000eb008130340c0bc307
  | 7, 6, 8 => 0x4c0e0342202c30600004008132440e034a470000400ab004c0e0340c70000204c0e8d80d03030700170010020600e0340c70000400821164130340c700056010020340c0bc2b700000008130380d120306000000100204c0e034f16000000100204c440342260000204c0e0340c0c23470000404c0e034a402c3070000404c0eabc0d0300b70000204d810340c0bc3070021b010130380d0300b70000409c020380d0302b7
  | 7, 6, 9 => 0x46840204c080380c700004528370380d0300b700056010020380d03057700004008138d4080380c7002b20100204c0e0340c700095008130380d048307002090109304c0e0340c7000560100204c0e07c4870001604c0e0340c02c30700004ac40204c0e0340c7000040080e0362a0302b700000008131f80e034306000fe0100204c0e0940c7000042680204c0e034b87000040081604c440340c7000000107708c420340c6
  | 7, 6, 10 => 0x5e0100204c0e0356370005e010020700e0342b7000040084904c0e034de70000404c3d2840d0300b70021b0100204c0e030177000045f4130380c05c0b70008b008130380d088307000040080e0340c0ad2970000478c0204c0e0340c700000008130380d24830600000008131100d030306001aa010130380d0300b70000204c0d58c0c0bc3070000400813038a4030177000040084904c0d0482f7001b40100204c0e0340c7
  | 7, 6, 11 => 0x100204c050302f6000560100204c0e0340c7001920100204c150380d700002024130380d03030700004008370380d031197000040094804c0e03422700004008130340c0bc40700095010e404c0e0340c700000008130382205c306010022b013038060340c8000560844904c0e0340c700004008130380d032557000040095004c0e0340c70000404c0e034820300b70000404c0e036b30300b70007c010db04c0e0340c7
  | 7, 6, 12 => 0x204c0e034a402c307000043ac0204c0e0340c7000041dc130380d0480b700000010020701b0180d600004008130380d0324f7001aa0100204c0e03017700056010e104c0e0347a700004124130380d0300b700004008b304c0d0302f70005e0100204c080380c700000008130380d1f430600004008130380d0301a70000204c0e9140d030307000040280304c0e0340c700000010021f80e0342b600004008130380d032b47
  | 7, 6, 13 => 0x4008130380d032b6700004008090380d0302b7000eb008130380d088307001d11582104c0e0340c700004008132d80e0341270005601013039d50340c700004008130340c0bcf9700004008fb06c0e0340c7000563842d04c0e0340c70000400813034220bd85700004ad4130380d0300b70000404c0d0302f02cee700002520130380d03030700056008130380d0883070008b010020380d0882b700004988130380d0300b7
  | 7, 6, 14 => 0x43840204c080380c700004009d004c0e0340c7000041dc0204c0e04817700004008134940e0340c7000000100204c080381260008b0100204c0e0346d7000040080a04c0d0302f7000560100204c0e07c127000040098704c0e0341270008b0080e0340c0ac30700004ae00204c0e0340c700004008130380d032b7700004008130380d184af700004268130980d0300b7000040b40204c0d0302f700004008130340c0be707
  | 7, 6, 15 => 0x40085104c0e0340c7000041dc0204c0e034a4700004008ac04c0d0302f700004008230380d030f87000040080104c0e0340c700004009480380d0302b700095010130380d2900b700056010130380d1200b700004008130f40d0306f700004ae40204c0e0340c700000010130380d23c0b6000042682104c260340c70000204c0d0302f6143070000204c0e6040d088307001d1010130380d0300b70000400a6204c0e030177
  | 7, 7, 0 => 0x560100204c0e0349e7000040701306c0e0340b7002ba0100204c0e0340c700004350130380d0300b7000bc010130380d2900b7000042680204c26030177000000100304c0e0340c6000040080e0340c44cf97002a50100204c0d0302f7000bc0100204c0d0302f7000560102104c0e03448700004084130340c0bc0b70000204c0e0180d08830700000010020e8060340c60005e010130380c05c0b7000045f40204d5d0340c7
  | 7, 7, 1 => 0x10130381205c0b6000042697d04c260340c700004aec0204c0e0340c700004008130380d290ad7000040082104c0c05c2f70000204c0e9840d0303070000204d100380d03030700002124130380d04830700004008130380d088407000bc010e104c0e0340c7000560100204c0e1201770000400813030170bc0b700004008130200e03030700004008130380d0303c7000043840204c0e03573700004008130380d0895b7
  | 7, 7, 2 => 0x404c0e0342202cee7000045f4130340c0bc0b70000443802058130380c70000204c0e0340c10030700000010130380d2900b600004008130540e0340b70000400813038bb0340c7000044380204c0e034127002bc0100204c0e0340c7000040081c04c1b03817700004008be04c0e0340c70000400813034a40302f700004008130380d5cc0c7000049dc029480e0340c700004008d404c0e030177000560100204c0e034617
  | 7, 7, 3 => 0x563f42104c0e0340c7000049780204c0e034127000041dc0204c0e07c0c70000204c0e0340c0c26870000000813034220bc306000560082104c0e03448700004008130340c0bdd4700004008130380d088f970000204c0e0340c0c2be7000040e8130380d0300b7000040082104c150380d700056010130380d0480b7000048340204c420340c7000000081303805030306002bd0100204c0e0340c70021b0100204c0d0302f7
  | 7, 7, 4 => 0x45f40204c0c05c2f70020401002124060340c7000000100204c0e29017600204010130380d0300b70000404c870380d0300b700004008130380d1200b700004268020d00e03433700004008132e4060340c70000404c0e0301702c30700004008130380d032bf7000130380d0300b3b8307000560102104c0e03412700004008130380d1e83070000400c4904c0e0340c700004008130380d088d67000040b40204c0e034227
  | 7, 7, 5 => 0x2028130380d03030700004084130380d0880b700000010130380d2080b60000400813039d8034a47000040083a04c0e030177000560100204c0e04817700004008131a00e0340c70000204c0e0340c358307000040082104c0e0344870002d008130380d0303070000425c0204c0e03412700004008ac04c0e0342270000204c0e0340c3e4307000568b40204c0e0340c700095010024740e0340c7000043f4130380d0300b7
  | 7, 7, 6 => 0x45f40204c150380d700004008130381f030af70000404c0e0180d0480b700004008160340c0bc2b700004008130380d030ec7000001582104c0e07c0c60000001002444060340c6000560100204c0e034a470000404c0e0340c02d617000040081303a5d0340c70000001002034220bc2b60008b0100204c0d030dd700004008131100d0300b7000040081303a270340c7000bc0100204c0e0342270000400813055910380d7
  | 7, 7, 7 => 0x2104c0e0340c02c30700000158130380d03040600004008130380d048ee700004008130382205c0b7000043f40204c0e030177000130380d0300b0c0ea70000404c080380d0300b70005e0109a04c260340c7000049f00204c0e0340c700004008130f40d0882f700004124130380d2900b7002040100204c0e030177000040082104c440340c7000022b0130380d03030700004008130380d032c07000040081303864030af7
  | 7, 7, 8 => 0x4008130380d378c070000204c3d0340c0bc3070000001002060200340c6000560082104c0e034127000040082104c0e088177000044600204c0e0340c700004009b704c0e0340c70002104c0e0340c0c0ea700004008130380d1f40b70000400813b047e0380d7000000080d0302f0ac30600000010130381f0300b6002a5008130380d030307000950100204c080380c7000bc008130380d030307000fe0100229c0e0340c7
  | 7, 7, 9 => 0x1582d04c0e0340c600004008130380d048ea7000040b40204c0e0347a700004008130380d089d4700004008138d4150380d7000560110e04c0e0340c7000040081303ac20340c700002084130380c05c307000040081303806034a470008b010028dc0e0340c70000204c0e030170c0ea70000400813038050314c7000040088004c0e0340c70000400813038060481770000204c0e0301702c307000040082104c0e0347d7
  | 7, 7, 10 => 0x56084130380d030af7000560125e04c0e0340c7001aa0100204c0e03422700056010e104c0e03448700004008131280e0340c70000400911124060340c70021b008130380d0303070017d04c0e0340c02c3070000400ac304c0e0340c700004444130380d0300b700002058130380d08830700000008130380d0303060000204c0e034a40303070000001002144130380d6000045f40204c440340c700004008130380d0cc2b7
  | 7, 7, 11 => 0x4b140204c0e0340c7000bc010130380c05c0b70000404c0e0340c02caf7000bc04c0e0340c02cee70005e0100204c150380d70000404c0e034ad0300b7000000100204c0e0343c6000043840204c0e0357570000404c0e7540d0480b700004b100204c0e0340c700004008130380d0328e70000204c0e0340c7503070005e01013039d80340b700000010130380d3780b60000404c0e034a43780b7000560100204c0e1900c7
  | 7, 7, 12 => 0x4008130380d032c8700056010130380d030ee700004008130380607c0c7002c70100204c0e0340c700004008d404c0e7600d700004008130380c05caf7000001582104c0e0301760000204c0e0368c030307000ae0100204c0e0340c7000000100204c0e035736000000100204c0e378176002c60100204c0e0340c700000010490180d0300b600004084130380d030af70017d008130380c05c307001aa008130380d030307
  | 7, 7, 13 => 0x56010e104c0e034127001340100204c0e0340c70000478c02124060340c7000000100204c0e0348960000478c130380d0300b70000400813038050300b70000001002124060301760000404c0e2900c05c0b7001920100204c0e0340c70005608413039d80340c7000043840204c150380d7000560100204c0e034de700004008130380d5cdd4700002124130380d0303070000400813039d5034a47
  | 8, 0, 0 => 0x4268130380d0300b71588b0100204c0e0340c8000560102104c0e0340c722c0400813039d80340c8000049780204c0e0340c700004008490380d0302b715804008130380d0302b800004008130540e0340c700056010130380d0300b70100204c0e7600d0302b800004008130380d0314c70008b0100204c0e03017700004008160700e0340c70117d008130380d0303080000404c0e7600d0300b701002084130380d030408
  | 8, 0, 1 => 0x1580400813039d80340c8254040082104c0e0340c80007c0100204c3d0340c71f0040081306c0e0340c800004008131f80e0340c7254040081308c0e0340c8178043840204c0e0340c822c042680204c0e0340c8001d70100204c0e0340c725404008130380d0300b8000560100204c0e030177010020700904c0e0340c80000425c0204c0e0340c717804008130380d0302f80109a008130380d0302b801002124130f40e0340c8
  | 8, 0, 2 => 0x10e10081c04c0e0340c80109a00813039d80340c8010020581306c0e0340c800004008138900e0340c701077008130380d030f8800004008130382603422700004008130380d030ee701002070130380d0302f8000041dc0204c0d0302f7011e32680204c0e0340c8000042680204c0e0301770000404c370380d0300b70120d5f40204c0e0340c80000404c0e0180d0300b72f004008130380d0300b80100204c1b2e40e0340c8
  | 8, 0, 3 => 0x40083804c0e0340c700004008130dc0e0301770000204c0e0980d03030700004528130380d0300b7000040081303806030177000040081377c0e0340c70000204c1b0380d030307000043840204c0e034127000560082104c0e0340c717804008130380d030308158042680204c0e0340c8010e1008130380d0302f80007c0100204c700340c700004008130380d0482f78107c0100204c0e0340c80100205813038260340c8
  | 8, 0, 4 => 0x100204c0e0340c0bc30815804008130dc0e0340c800004008130380d031197000040082104c0e0340c701002520130380d0303081580400813038060340c801002070130380d03030800004008130380d030ea73f8560100204c0e0340c80100204c37039d80340c8254045f40204c0e0340c8000000109a04c260340c60100204c0e019d80340c800004008130380d03107700004008130380d0300b70100204c0e034a40300b8
  | 8, 0, 5 => 0x100204c0c05c2f60100204c3d06c0e0340c80008b0100204c0d0302f70000404c0e7540d0300b70005e0100204c0e0140c70109a008130dc0e0340c88308b0100204c0e0340c81f004008130380d0306f8000049dc0204c0e0340c7000040080e0980d0302b7010e1008130380d0303083f8042680204c0e0340c8000040081b0380d0302b700004008130340c0bc2b700004008130380d04830700000010130340c0bc0b6
  | 8, 0, 6 => 0x100204c150380d6000041dc0204c420340c7010020844904c0e0340c80100204c3d0380d030148000560100204c0d0302f7011b32680204c0e0340c886c045f40204c0e0340c8010770081604c0e0340c80000409c0204c0e0340c700004008137600d0302f70120d0081c04c0e0340c801002124130380d0300b80100204c3d21c0e0340c8000040080e0340c0ad137000041dc0204c0e03422701002b241c04c0e0340c8
  | 8, 0, 7 => 0x10130380d0880b6010e10b40204c0e0340c8254040081c04c0e0340c81f004008130380d0302b8010020281c04c0e0340c80007c010130380d0300b70005e01002070130380d7a945e0100204c0e0340c8000950100204c0e0347d700056010e104c0e0340c70100204c0e0340c0c15b8000042680204c0d0302f71580400813038200340c8010024441604c0e0340c82545e0100204c0e0340c800077008130380d030307
  | 8, 0, 8 => 0x22c040081604c0e0340c80000004c0e0340c02c30601077008130f40e0340c80008b0100204c0e0342270117d0081303aca0340c8000000100204c440340c60117d0084904c0e0340c8000950100204c0e03412700004008130dc0d0302f700004058130380d0300b700004008130380d0882b7001e10100204c0e0340c725404008130380d0302f822c7c0100204c0e0340c8000000100204c7e0380d675c040081306c0e0340c8
  | 8, 0, 9 => 0x1f0042680204c0e0340c80100204c1b0380d0300b8000040094804c0e0340c700000008130380c05c306000560100204c0e03422700004008130380d2900b7001700100204c0e0340c725404008130380d03030800004008130380d030cf70008b008130380d030307000040080904c0e0340c786c5e0100204c0e0340c8000000100204c0e0881760000204c0e0340c0ac30700004008132280e0340c700056010020600e0340c7
  | 8, 0, 10 => 0x22c04008130f40e0340c81f004008130dc0e0340c8010e1008130380d031d4800004008130340c0bd8573f87c0100204c0e0340c800004008130380d0320570100204c3d0380d0302b800056008130380d0303070008b010020380d0302b70100208413038260340c8010020841306c0e0340c80000204c0e7600d0303070100204c2306c0e0340c8158040081604c0e0340c80100204c1b0380d0310780100204c0e0980d0300b8
  | 8, 0, 11 => 0x4008134400e0340c7000040084904c0e0341270000204c370380d03030700004008132840e0340c70000204c0e0180d0303070117d00813038260340c8010021241c04c0e0340c800000010020d00e0340c60000204c0e6040d0303077a004008130f40e0340c800004008130380d03030700004008130dc0e034227000040081303806034227010fd0082104c0e0340c8000eb008130380d030307178040084904c0e0340c8
  | 8, 0, 12 => 0x744043840204c0e0340c8000040081604c0d0302f701002124130380d030308a94950100204c0e0340c8010770082104c0e0340c8000000100204c0d0882f60100204c0e0340c02ca081780400813039f00340c8000040092404c0e0340c725404008ac04c0e0340c817804008d404c0e0340c801077008130380d0300b800004008130380d030407010e10084904c0e0340c800004008134780e0340c70000204c0e03563030307
  | 8, 0, 13 => 0x4084130380d0300b7011b3008130f40e0340c8010775f40204c0e0340c80000404c230380d0300b700004008ac04c0e0340c70100204c0e0340c0ac0b81780400813038260340c80000400a3704c0e0340c7000040080a04c0e0340c70109a008130d00e0340c800004008130380d030d67000040b40204c0e0340c700000008130340c0bc30600004008130380d030f970100204c370f40e0340c80000404c0e0340c02cee7
  | 8, 0, 14 => 0x100204c23039d80340c80100204c0e7600d0300b8000040082104c0e030177000040081308c0e030177010e100813038260340c800004008130382603412700004008130380c05c0b700004008130f40d0302f722c040082104c0e0340c8000041dc0204c0e03467701002084130380d0302b822c04008130380d0300b800000010020340c0bc2b622c040083804c0e0340c8002a50100204c0e0340c7000bc0100204c0e0340c7
  | 8, 0, 15 => 0x109a0081308c0e0340c800000008130380d08830600004008130380d031d470100204c0e0980d0303080117d008130380d0302b8158040082104c0e0340c8010020598404c0e0340c8254040084904c0e0340c80021b0100204c0e0340c7000045f4130380d0300b7000040081604c0e034227158040081308c0e0340c80100208413039d80340c800004008130380d2900c7010020284904c0e0340c815804008130380d0300b8
  | 8, 1, 0 => 0x40084904c0e0340c701002084130dc0e0340c8158045f40204c0e0340c80100208413038060340c8010770081c04c0e0340c8010e1008136300e0340c80100204c370380d0300b8744950100204c0e0340c8012772680204c0e0340c80100204c0e0180d0300b8000045f40204c0e030177001aa0100204c0e0340c7178041dc0204c0e0340c800002058130380d030307000000100204c200340c622c045f40204c0e0340c8
  | 8, 1, 1 => 0x11f55f40204c0e0340c8001d10100204c0e0340c722c5e0100204c0e0340c80100204c3d2d80e0340c8000042680204c260340c70008b0100204c440340c70005e010130380d0300b70109a09c0204c0e0340c801002528130380d0300b801002084137e00e0340c88245e0100204c0e0340c80000404c0e0340c02d497010773840204c0e0340c80000400a6204c0e0340c71f004008130b00e0340c8000041dc0204c0e034127
  | 8, 1, 2 => 0x75c7c0100204c0e0340c8000040081c04c1b0380d700004008d404c0e0340c700004384130380d0300b700000010130380d0480b60100204c0e7540d0300b8000040082104c0d0302f7000040081306c060340c70000404c0e0340c0bc0b70005e0100204c0e03017700004070130380d0300b70117d008130dc0e0340c801077008130380d030308000560100204c0e03448700004008130340c0bc0b70117d00813038060340c8
  | 8, 1, 3 => 0x109a0081c04c0e0340c8158043840204c0e0340c822c04008130380d030308000040083a04c0e0340c7000560100204c0e034127000045f40204c0d0302f7000000100204c0e034a46158040081c04c0e0340c80000404c0e0340c02c3070000400816038060340c7000000100204c0e04817600004008130380c05c2f722c043840204c0e0340c8000040081c04c0e0301770008b0100204c0e0341271585e0100204c0e0340c8
  | 8, 1, 4 => 0x10020841604c0e0340c815804008130380d030308000040082104c0e03422700004008130380d03014701002070130389d0340c801002058130380d0300b8254041dc0204c0e0340c80100204c0e7600d03030800004008130380d0880b7000043f40204c0e0340c7002040100204c0e0340c7000040081321c0e0340c700004008130380c05c3071f0040081308c0e0340c817804008130dc0e0340c81780400813038060340c8
  | 8, 1, 5 => 0x95010130380d0300b7810040084904c0e0340c80100204c0e6040d0303080005e0100204c0d0302f7000047ac0204c0e0340c70117d8b40204c0e0340c800002084130380d030307010eb008130380d0303080000204c0e0340c0c0ea700004008130200e0340c7010e1008130dc0e0340c8010e100813038060340c8011f53840204c0e0340c800004008130dc0e0341270000400813038060341270000204c0e0340c02c307
  | 8, 1, 6 => 0x5e0100204c0e7600d77a0950100204c0e0340c8000000100204c0e034de6000043840204c0d0302f7000000100204c0d0482f60017d008130380d030307000040091104c0e0340c722c950100204c0e0340c8000bc010130380d0300b70100204c0e03563030308011b33840204c0e0340c80117d0081604c0e0340c80100204c370380d030308000041dc0204c0e0340c70100204c0e0180d0303080100204ddf0f40e0340c8
  | 8, 1, 7 => 0x1f0040081c04c0e0340c80000478c0204c0e0340c7001e80100204c0e0340c700004008130f4260340c7010024444904c0e0340c8178040081604c0e0340c80008b0100204c0e0340c7010770084904c0e0340c800004008130340c0bc3070000001002124060340c600000010130380d0300b60000404c0e034a40300b7158950100204c0e0340c80110e0082104c0e0340c800004008130380d030af7000001582104c0e0340c6
  | 8, 1, 8 => 0x22c040084904c0e0340c800002520130380d030307000043ac0204c0e0340c7000040081604c0e034127000043840204c0e03422700004124130380d0300b786c560100204c0e0340c825404008130380d0320180100204c0e0340c02cee8000560100204c0e0340c725404008130dc0e0340c80005e008130380d0303072540400813038060340c80117d008130380d032238000001f00204c700340c6010970082104c0e0340c8
  | 8, 1, 9 => 0x17804008130380d0314c8158040084904c0e0340c800004008130380d0320170100212413039d80340c800004008130380d58c0c7000040081c0380d0302b701002058130380d030308000950100204c0d0302f700004008130380d088307000047d40204c0e0340c701002084130380d0300b8011e30084904c0e0340c8000040084904c0e030177000e1008130380d0303070000400813039810340c700000008130380d048306
  | 8, 1, 10 => 0x17804008130380d0300b800095008130380d030307000950100204c0e0342270000400813039d50340c700000010130380d2900b6000000100204c0d0302f60117d0082104c0e0340c8744560100204c0e0340c80000204c0e0340c0c15b7000043840204c0e0347a70117d008130380d0300b80100207013038700340c8000046cc0204c0e0340c725404008136f80e0340c8000040081604c3d0380c700004008130340c0bd227
  | 8, 1, 11 => 0x10772680204c0e0340c8010e15f40204c0e0340c8000040084904c0e03422701002084130380d0303080100204c0e0340c0c0ea80100204c0e0340c02c308000000100204c080380c6000560100204c0e07c0c7000040098704c0e0340c7010e10082104c0e0340c8000040082104c0e03412700000008130380d030306010e1008130380d0300b800004008130380d0480b7178040082104c0e0340c8000048b40204c0e0340c7
  | 8, 1, 12 => 0x15804008130380d030af8000044380204c0e0340c700004008130380d03223700000010130380c05c0b600002124130380d030307
  | 9, 0, 0 => 0x22c04008130380d031c00010130380d0300b601077008130380d031c040084904c0e0340c700004008130380d0318950100204c0e0340c70100204c0e0340c0c1c043840204c0e0340c700004008130380d049804008130380d0302f701002070130380d031c5e0100204c0e0340c70117d008130380d031c040082104c0e0340c70100204c230380d031c04008130380d0300b7
  | 9, 0, 1 => 0x8130380d03030601002058130380d031c000100204c0e03422600004008130340c0bd804008130dc0e0340c70100204c0e0180d031c560100204c0e0340c70100204c0e7600d031c000100204c0e030176
  | 10, 0, 0 => 0x100204c0e0340c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x39fe600000000000001fe00000000000181b6ffffe00000000000001fffe60000f0001ffffe00000fffc0000000000000000001ffb6
  | 0, 1 => 0xfc0001ffe003f003f001fe1fe3800001c1c19e1ff0e38c3838799b60fffe00001ffff0fffdfffe7fffe00001fe386000000001c1c19ffff
  | 0, 2 => 0xffffe3e3e61e000fc01ffc19ffff0e38c38387ffb6ffc0e3e00600000fc01fe001ffc0f1c73c7c7866490ffffffffe00000000000001fe00
  | 0, 3 => 0x1c1c180000f000001fe00000003f03838600000ff8dfe387fff60e3fc39fe7ffbeffffe3e3e60000f000000001ffff0fc01fe0000000
  | 0, 4 => 0xf03f00000000000000001fe0000000001c1c19e038ffc0000000000000001fe000000000000383860000f0000000000000003f001fe00000
  | 0, 5 => 0xffc0ffe01e01c70fc0e01fe001c7f00000000000000fc0000001fe00f03fe01ffe003f0e001fe001998000000383860000003f1fe01e01c7
  | 0, 6 => 0xfc00000000000003f001fe1fffff000e0001ffe0700001fe001fe0000380383879830f00000001ffe00000000000199b600001fffffffff
  | 0, 7 => 0xffffe00019ffff0000000001fe00003f1c1ff9fffff1c73c7c780049f03f000000000000001fffe00000f000e00007fe00f0001fe0000000
  | 0, 8 => 0xe00039c01ffbe000003838600000fc00383860000003f000001fe0000001fe001ffc00000001fe1fe000ff8e3838799f70fffffffffffff
  | 0, 9 => 0xfc01c1c19ffff0ff8c38387ffb60e3fc38387ffb60fc0ffe001ffc70fc00000000000000003838600000fff1fffe1fff80e38c383860000
  | 0, 10 => 0xf03fe01ffffffffffffffffe0000f000000001fe0000001c1c19e1c00000001fe1fe38003fffe000003f0fffc3838799b6f007201c780009
  | 0, 11 => 0xfffc3838799b6ffffe3838799b6f000e00001fe00003f001ffffe3ff000200019fe01ffc01fe001ffc0003f001fe1fe380000038387fe00
  | 0, 12 => 0xe000383879980f0003c7c78664900001ffff8000000001c1c19ffff0fffc00000000000001ffffe00000e38c38387ffff0fff0383860000
  | 0, 13 => 0x1fe01e01c7003f00000000000e38c383879980f0001c1c1800000000000000000000001c1c180000f000000000000000001c1c180000
  | 0, 14 => 0xffc01fffffffc0ffc0ffe01e00000e3fe3838799bf0000039fe600000ff8c3838799b6f03fc01ffe003e000000000181b6003f0000000000
  | 0, 15 => 0xff8c38387fff60e3fc3838799b60e38c0000181b6ffffe01fe1fe380000001c01e1be000003838781b6000003838600000e38c0038199b6
  | 1, 0 => 0x3f00000000000fff000001fff80fffe38387ffff0fc01fe0019980f03f001ffe00380fffe3838799b60fc00000000000f0001fffe00000
  | 1, 1 => 0xff8c38387fff60e38c3e3e799b6ffffe3e3e618000e3fc38387ffbeffffffe001ffc000001c1ff80000f1c73c7c780000ffffe3e3861e00
  | 1, 2 => 0xf03f001fe1fe3800000000000000fffffc1c19e1ff00000000000000f0001fe3860000000003838799b60fffe39fe7ffff003f000381fe38
  | 1, 3 => 0x3f001fe1e0380e38c3838781b60038000381fe30f0071c7c7866080e3fe3838799b6f03f1ffffffe38003f001fe1983000001c1c19e1ff
  | 1, 4 => 0xfc01fe001fe00f0073c7c786649fe3fdfffff99b60fffe38387fffff0001ffffe00000fffe38387f9ff0fffe01fe1ffff003f000001fe38
  | 1, 5 => 0x1ffffffffe38387ffff0fffe000000000f0001c1c1800000fc01fe001e1c0f0001ffc180000f1c73c1c186049f0001fe001e1c0
  | 1, 6 => 0xf03fe01fe0003800001c0001ffc00e38c3838799b6f0001f9ffe00000e38dfe38799b6f03fe003e600000e00039fe7ff800e38c3838799b6
  | 1, 7 => 0xf03f001ffe00000fff1c1c19e1ff003f038387fe00ffffe00001ffff0fffe000000000003f000001ffff0e3fc0000000000e38c383879830
  | 1, 8 => 0x3803838600000fc0ffe001ffc0f0001c7c78660000001c7c79e7ff0fc0038387ffc0ffc0ffe00601c6fffffc7c780000f0000000000000
  | 1, 9 => 0xfc0e0000001c70ff8c3838799b60000001c01fe38f0073fffffffff0e0003838799b6ffffffe00000000fc00380019980f03f1ffffe0000
  | 1, 10 => 0xf0073c7c786649f000e0001e0007f0001ffffe0009f00003838600000e0003838799b6003f001fe1fe380e00038001ff80ffc0ffe01e01c7
  | 1, 11 => 0xfe3fc000000000f0001c7c780000ffc0fffffe01ff0fc0ffe01fffc7f000039fe60000003f000381fe30f0001ffffe003fffffe3e3e60000
  | 1, 12 => 0xe38c0000199b6f03fe01ff8003f0fc01c1c19e1fff0001c1ff800000e000383860000000003838799b6f0001fffffe1ff0fc01fe001ffc0
  | 1, 13 => 0x1e1ff0fffe0000000000e38c000000000f0002000180001f0001fffffffff00001ffffe0000f1c01c7c786640f0000000000000
  | 1, 14 => 0xfffe00001ffff0fffc38387fffe00001c0001e1f6f0001c1c1860490fc01fe001ffffffc0ffe01e01c00e38c3e3e79fb6000003838781b6
  | 1, 15 => 0x3fe01fe1fe3ffffffffffffe38fe38c3838799b600001fffffffff0fc0038001ff80f1c71c7c786648f000001ffe0000003fe00000003f
  | 2, 0 => 0xf1c03c60180041003f1c0001ffc0f1c73c7c7860490000001fe00000ffc01ffffe0000003803838799b60e38c3838799b6ffffffe01e01ff
  | 2, 1 => 0xfc01fe01fffc7f0001c1c19e1ff003f1fffffffff0000001fe1fe38ffffe39fe6000000001c1c1981b60fffe3838799b6ffc0ffe00001c0
  | 2, 2 => 0xfc01fe007ffc00e38c3800199b6ffc0fc7c79ffffffffe01ffe0000f03fe000000000f0003ffffe00010fff1ffff9ffff0e38c39fe799b6
  | 2, 3 => 0xfffe00001ffc000001c1ff9e1ff0fc01c0001ffc0f1c73c7c786608003f001fe1fe38ffc01fe01e01c00000001ffe003ffe38dfffffffb6
  | 2, 4 => 0xfc01fe00000000038c0000181b60e3fc3838799b60ff8c000000000ffc0fffffe0000f0001fe01e0000ffffe01ffe01ff0e3fc38387ffff
  | 2, 5 => 0x3f001fe1fe000fc003838781b6ffc01fffffffff0000000380000000000383860000f0001c7c786649f03fe01ffe00000fc01fe001ffc9
  | 2, 6 => 0xfffe00001e1ff003f001ff9fe39f0001c7c780000fffffc1c19ffff003f201fe1fe390000038387e1b6003f0383860000ffffe000000000
  | 2, 7 => 0xf0001c1c1800000e3803838799b00fc01ffc1800000fffe3e3e79fb6ffc0fffffffffffffffc7c7801fff0001c7c79fe0000381c0381fff6
  | 2, 8 => 0x38038386003000380383879830ffffe01fe0003800001c1c79e1ffffc01fe00001c00fffffffe1fffff03ffffffe01ff003f000001fe38
  | 2, 9 => 0xfc01fe001ffc00fff1fffffffff0000038387ffff00001c7c7866490fff00000000000fffffe001ffff0fc0000001ffc00fc01fffffffff
  | 2, 10 => 0xe38dfffe799b60fc01fe001ffc00fffe38387ffff000003838798000e38c0000199b60fc01fe001ffc00fffe3838799b6f0000000000000
  | 2, 11 => 0xe38c3838799b6000003e3e600000038001fe1fe300ff8c00001fff600001fe001ffc0f03f001ffe003fffffe3e3e61e000fffc00001fffe
  | 2, 12 => 0xf03f1c7ff9fe380000001c600000003fe01fe1ffff0e38c3e38799b60e38dfffffffff0fc0ffe001ffc00fffe0000199b6003f1ffff9fe38
  | 2, 13 => 0xffc000000000000fff1fe001ffc0000000038781b600000383879830f0001ffffe00000fc01fe01fffc0ffc01c7c780000000003e3e61e00
  | 2, 14 => 0x3fe38386003ff03f1ffffe0000f0001c7c7860490e3fe38387ffff0fffe383879fb600001c1c19fe000fffe3e3e7ffffffffffffffffc0
  | 2, 15 => 0xffc01fe387ffc0f03fe01fe00000fe38dfffff99b60fffe003e7fffff03fe01ffe00360fffe383861e000fffe38387ffbef1c01c7c786649
  | 3, 0 => 0xfff0000000000ffc01fe01fffc00fc01fe00001c000001ffc180000003f00038199b6f03f038387983000001fffffffff00001ffff9e1ff
  | 3, 1 => 0xffffc6019ffff0038c3838600000ff8c38387ffff00001fe001e1c00e38c00001ffb6f03f1c1c19e0380fc01fe001ffc70fffffe01fffff
  | 3, 2 => 0x1c1c19e1ff0e3fc38387ffbef00003838600000ff80383879830f000e000060000ffffe38387ffb60e38c0000000000fffe00001fff6
  | 3, 3 => 0xfffe3838600000ff8e3838799b6f0001ffff80000003f000001fe00ffc01ffc19ffc00ff8c0000181b6f1c73c1c786649003f001c01fe38
  | 3, 4 => 0x1c6001fe000fffe3838799ff0e3fc383860000ffff0000000000fffffc7c79fffff1c03c7c786649f0001fffffffff0fc0038387fe00
  | 3, 5 => 0xffc01fe001ffc00fc0ffffffffff000003838799b600001c1c19e1ff003f001fffffffffffe00001fe000e38e3838799b70fc01fffe7ffc0
  | 3, 6 => 0x1c1c1800000e38c383879fb60e38c383860000fffffffc180000f03f1fffffffff00001c7c19e1fff00000001e00000fffffffffffff
  | 3, 7 => 0x3f1fffe7fe380fc01c0001e1c00fffe00001ffffffffe3838618000fffc01fe1fe380000038387ffb6f1c03c7c78004100001c1c19e1ff
  | 3, 8 => 0x1e1b60fffe3838799b600001c1c19e7fff0001c7c7800000e3fc000000000ffc0ffe001ffc0fffffc7c79fffff0071c7c780000
  | 3, 9 => 0x1fe001ffc00e38c3838799f70e38c38387fe00f0001fffe60000f000e000000000ffc01ffffe01c000001c7c79e1ff0e38c00001e1b6
  | 3, 10 => 0xffffe39fe7ffbef03f001fe1fe380ffffc1c19ffff0fffe000001e00f1c020600000000fff1c1ff9ffffffffffffffe1ff0fffdfffffffff
  | 3, 11 => 0xe3fdf9ffffffffff8c3838799b6003f1c7ff9fe7900001fffff99b600001ffffe01fff0001fe01e01c70e38dfffff99b60e38df9f9ff9ff
  | 3, 12 => 0xfffffc1c19ffff00001c1fffe1ffffffe00001ffc0ffc0ffe007ffc0ffff1ffffffff80ff8df9f9ff9ffffffe01fe0000000001fe001ffc0
  | 3, 13 => 0xf0001ffffe1e00f000000000000000001fffffffff0fff1fe001ffc0ffc01ffffe0000fff8dfffff99b60ff8dffffffffffffffc1ff9ffff
  | 3, 14 => 0xf03fe01fe1fe380e3fc00001ffbefe38dffffff9ffffc00383879980ffffffffe1fe380ff8dfe38799f6ffffffe3860000003f0003819830
  | 3, 15 => 0x3f001fe000380ff8c00381fe30f000001ffe003f00001fe01e0000ffffffe00001c00ff8dfe3860000f0001fffffffff00000000000000
  | 4, 0 => 0xffffffff9fffff0fffe00001ffffffc0e000000000ffffffffe1fff8fe38c39fe799b6f0001f9f9fe1ff000003e3e61e000fc01fe01801c7
  | 4, 1 => 0x1f9ffe0000003f1c1c19fffffff8dffffffff6fffffffc19fffffff8e3e38799b600001ffc19e1ffffffffe387fff6003fe00001ffff
  | 4, 2 => 0x1c600000000fffffe001ffc0fffffffff9ffff0000000000003ff0073ffffe000900001ffffe0000fffffc6018004100381c1ff999b6
  | 4, 3 => 0xf0001fffffffc0fffffffffffff60fffffe387ffffffffffffff99b60fc01fffffffff0fffff9f9fffff0e001fe001ffc0
  | 4, 4 => 0xffffc1c19e1fff0001ffffe01c7fffffc1ff9e1ff003f1c1c19e1ff01c720000066490fffc39fe7ffbef03f001ffffe38003f001ff8003f
  | 4, 5 => 0x1fffffffffffe003e7fffffe38c000000000003f1c1ff9e1fff03fe01c18003ffe3fe3838799b60000001fe1e0380fc0e000000000
  | 4, 6 => 0xfc01fffe1ffc000001fffffffff0e38df9f9fffff00001fffffe1ffffff001fe1fe380e001fe0019980f03f039fe7fe3800001fe387e1f6
  | 4, 7 => 0x1fff9fe1fffe38c01fe19830f0000003e60000fe38dfe39f99b6fffffffffffff8f000001c7800000fc01fffffffc0003f1fffe1fe38
  | 4, 8 => 0xf00720000000000e38c3838799b60e38dfffffffff0e3fdfffffffff0fffffe001ffc000001c601800410ffffc1ff9fffff03f1fffffffff
  | 4, 9 => 0x1ffffe0000fe00dfe01e0186f03f1c1c19e1ffffffffffe7fffe0fc01fffe1fff8f0001ffc1fe1fff0001f9f9e0000fe38c000000000
  | 4, 10 => 0xfffe3e3e7ffff00000000000000f03fe00386003600001fffffffffffc03fe019ffc10e001fe001ff800fffe00001fffff1c03fffffffff
  | 4, 11 => 0x3e60000f0001ffffffe00ffc0fc1c19e1ff000000001e00070fffe000000000fe3fc000000000fe38c39fff99b600000000001e00
  | 4, 12 => 0xfe3fdffffffffff03fe000000000ffffe01fe1ffff0fffffffffffff000000000066490fff001fe1fe3800001fffffe1fff0001c1fffe1ff
  | 4, 13 => 0xfffe000000000ffffffffe00000003fe0000000000fc003800199b6f03fffffffffff0ffffffc19ffffffc01fffe1ffc000001fe387fff6
  | 4, 14 => 0xfe3fdfffffffbe0e38dfe387fff6f03f1fe001fe00ffff1ffffe0000f03f1fffffe1ffffc01ffc19ffff0e38c0000000000fc0dfe00601c6
  | 4, 15 => 0xff8dfffe7fff60fc0000001ffff0fc01fe3e7ffc0fe38dfffffffff0000001fe1fe3800000000000000f03f1c1ff9fe3800001c1ff9ffff
  | 5, 0 => 0x1ffc19ffff00000060600600003f000001fe380fc01ffff9ffff00001c1ff9ffc0fe38c3838799b60fffe00001e1ff0e3fdc1c19e1ff
  | 5, 1 => 0xf0001c7c79e1ff00001ffffffe38ffc01fffffffff00001ffffe000001c73ffffffffff03ffffffe00000fc0fc1c19e1fff000001fe1e038
  | 5, 2 => 0xe00000000701c73c1c19e7ff0e38c39fff99bf01c720000006000ffffc7c79ffff003fe01ffe003f00072000000009000003e3e60000
  | 5, 3 => 0xffffe003e61e00ffc0e3e3e61e0000001c1ff9fffff0001c1ff9e1fff0073c1c79e1ff0ff8dc0001e1f60ffffffffffffffffffc6019ffff
  | 5, 4 => 0xfff8dfe001ffc0fe38dc1c19e1ffffffff9f9ff9ff01c73c7c7866490fc0ffffffffffffffffffffffffffff00000000000e38df9fff99b6
  | 5, 5 => 0x3f000001fe38f00003838781b600001fe001ffc0fe38df9f9ff9fffff8dffffe0000ffff1fffffffffffffe39fe799b6ffff1fffe1fff8
  | 5, 6 => 0x1c72000000000f038c01ffe00360fff1fe001fff80fffe0000001ff003f001c01fe38ffffe3e0060000fe3fc39fe7ffbe0fc73fe001ffc9
  | 5, 7 => 0x1c7c78000000001fffe1fff8fffffffffffe00ffffe000001e00fe38dc1c1981b6ffffe00000003fffff1fffffffc0ffffdffffffffe
  | 5, 8 => 0xfffffffffff9ffffffe000006649f0001ffffe6649fe38df9f9f99b60e38dfff9ff9ff0fffffffffffff0e3fdf9f9ff9ff0fffe3e3e61e00
  | 5, 9 => 0x38001fe198300ff8dfff9ffffff1c73c60186649
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x58248fbfeeaa920492092921fe00224974949bc1fffffff25255556dd9249fffeeaa92f9249ffffeaa92dfffd25245556c26db7dbdbbffff
  | 0, 1 => 0x8fd212448b555244bf093fe1fe3822497c9c9be1ff1e38c7878f99b606db600001556ddfffdfffeffffe99209fefaeaa9226db7dbdbbffff
  | 0, 2 => 0xddb68363641e00afdb7ffdbbffff1ebacfafafffb6990082400400008fd21fe921ffc0e1c7387870664906db6dadabffff44b6093b61fe00
  | 0, 3 => 0x22497c9c9be1fff9249b7ff4aa105cbf8797cfdcba9ffadfefaffff65ebfcfbfefffbed9248242440000f92492525400008fd21fe921ffc0
  | 0, 4 => 0xfdbf92525554284024093fe0aa1022497c9c9be1fffffff25255556d89001fe920aa80182087878e8892f924925254000044bf093fe1fe38
  | 0, 5 => 0xbb40f6c01e01c74264693fe0ab55fb6df25255416d8fd21b6921ff40702de016de003f8f921fe921ff8058248797ce889244bf04924b54aa
  | 0, 6 => 0x8fd2124001554044bf093fe1fe383492e9293ffe078d921fe921fe801c3887878f98b2349289293ffe0226db75959bddff00000dadaaaa92
  | 0, 7 => 0x26db600011556d8d921b6921fe0066ff7dbffbffffe1453050500049fffff25255556dc9241fffe0aa901492892925fe00f9249ffb74aa80
  | 0, 8 => 0xe9b4fbdabffbed92497d7ce88929ff297c78fddd244bf093b61fe288fd21fe921ffc044b6093fe1fe101e78e7878f99f706db6dadabffff
  | 0, 9 => 0xafdb7ffdbbffff9ffadfefaffff65ebfcfbfefffbe8fd27fe921ffc5afdb725011556d18208fafaeaa92cfff1fffe1fff81e38c7878f99b6
  | 0, 10 => 0x702de016de003ffffffffffffffffdb69b7b75fe0022497c9c9be1ff44bf093fe1fe3889097fe920aaaddfffd7d7cfddfe60052010500009
  | 0, 11 => 0xfffff7d7dfddfffffff7d7dfddff3492e92935fe0544bf093febfe3a2492292931fe01fff69ffb75ffc0cdbf1b7fe1fe381cb28fafaffe92
  | 0, 12 => 0x1e3087878f999220002828302201e9241ffffaaa9222497c9c9be1fffffff25255556df9249ffffeaa921e38c7878f99b6dfff97d7cfddfa
  | 0, 13 => 0x4800a008244bf093b61fe281e38c7878f99b6f9249ffffeaa9226db701011556d26db7dbdbbfffffffff25255556d20001dbdbaaa92
  | 0, 14 => 0xfff69fffffffd2bb40f6c01e01c71e39e7878f99bfd9249fffeeaa929ffad7c78fddf6702dc016de003e1a28c6868f81b644bf0012415428
  | 0, 15 => 0x1efacfafaffff65ebfc797cfddbe1e38c6868f91b6fffffb7ff5ff7d22497c9c9be1ff1a28c7878f89b6992097c78e88921e38c7878f99b6
  | 1, 0 => 0x66ff701251556d06db00000155685effe797cfddff8fd21fe921ffc0702d8016de003a1efbe7878fddff8fd21b6921ff40f9249ffff4aa90
  | 1, 1 => 0x1efac7878fddf61e38c7a7af9bb6ddb68363641e001ebbc7878fddbefffffffb75ffed60241dbffaaa92e1c73878706649ddb68363641e00
  | 1, 2 => 0xfdbf9b7ff5fe3840240012400000fffffededff5ff626d701251416df9249ffffeaa92182087878e88925effefbfefffff04bb010781dc38
  | 1, 3 => 0x44bf093fe1fe381e38c7878f99b604ba092fa1fe30e18718787066081e39e7878f99bffdbf9ffffffeba44bf093fe1fe3822497c9c9be1ff
  | 1, 4 => 0x8fd21fe921ffc060052838702209ffbfdfffffffbe1efbe7878fddfff9249ffffeaa921efbe7878fddff46ff693fe1ff7d049b0000015428
  | 1, 5 => 0xfffff7d7dfddff1efbe20205556df9249ededea0928fd21fe921ffc0f9249ffffeaa92e1c73858506449fb6dfffb75ebed
  | 1, 6 => 0x702de016d4003d06d21da921ffc07e3cd797df99b6f9249ffffeaa929f38dfefafbbb6502480024400005eb68fbfefff925e3cc797cf99b6
  | 1, 7 => 0x702d8016de003aefff7ededbf5ff5cbf8fbfeffebafffff25255556d26db701011556d06db600001556d5ebfc21245552c1e38c7878f99b6
  | 1, 8 => 0x1c3887878f98b28fd27fe921ffc5e186187870660022497cbcbbe3ff1ef287878fddd2bb40f6c01e01c7fffffa7a75776de1041050500000
  | 1, 9 => 0x2406000000145bffbf7d79fddff049b093da1fe3860052dbdfaaa9b1e3087878f9992fffffffb75ffed8fd217c101ddc0fdbf9ffffffeba
  | 1, 10 => 0x400408286022003000e0001e0007f9249ffffeaa92f92497d7de88921e38c7878f99b6ddbf9b7fe5fe380e920fa921ff80bb40f6c01e01c7
  | 1, 11 => 0xfffff25255556de1041878702200bb40f6c49e01d78fd27fe92bffc7f9249ffffeaa9244bf093fe1fe38f9249ffffeaa92ddb68363641e00
  | 1, 12 => 0x1e38c6868f91b6702de016de003fafdb7edc9bf5fff9249ffffeaa921e3087878f99921a28c7878f89b6fb6dffffffebffafdb7ff931ffed
  | 1, 13 => 0x224974949bc1ff06db600001556d5e3cc21245112420002000100001f9249ffffeaa9200000dadaaaa92e1c61878706640fdb69252555400
  | 1, 14 => 0x1efbe6868fd5ff1efbc7878fddfe22497c9c9be1ffe14538585060498fd21fe921ffc0bb40f6c01e01c71e38c7a7af9bb65a2dc797cfc9be
  | 1, 15 => 0x44bf693fe1fe3dffffffffffffffff3cd7d7df99b600000dadaaaa928fd21fe921ffc0e1c7187870664870248016de00120009600000002d
  | 2, 0 => 0xa140304010004166ff7dbb71ffede1c7387870664944b6093fe1fe10ffffffffffffff1e38c7878f99b63efbf7979fddffbb49f6c01e01ef
  | 2, 1 => 0x8fd21fe92bffc2fb6dfededfe1ff44bf0dbfebfeba0000092da0aa10ffffffffffffff22497c9c9be1ff9ffbf7c78fddffbb40f6c01401c5
  | 2, 2 => 0x8fd21fe921ffc01e38c7878f99b6a3407868302345fffff256df557f702de01254002df924bffffeaa93efff7ffffbffff5e3ccfbfefbbb6
  | 2, 3 => 0x6db600001556d626d7dbffbebff8fd21fe921ffc0e1c73878706649edbf1b7ff1fe38bb4096c01e01c2000000048a0012ffbedfffffffb6
  | 2, 4 => 0xafdb7ff931ffed1228c4868f81b67efff797dfddff9ffad242055564fb64fffffeabd7b90096c01e0082726de016de017f1efbe7878fddff
  | 2, 5 => 0x44bf093fe1fe389ffad7c78fddf6ffffffffffffff182087878e8892b92097d79e8892e1041878702200702de016de003f8fd21fe921ffc0
  | 2, 6 => 0x1efbe6868fd5ff44bf093fe1fe38e1041050500000ffffffffffffff44bf293fe1fe391a28cfafafebb67efff797dfddfffffff25255556d
  | 2, 7 => 0xe10418585020001e3887878f99b2afdb7ffdbbffff1ebac7a7af9fb699008fedaeaa92e34d705050016de596197971fe0006fa5dafabfff6
  | 2, 8 => 0x182887878e88b29dba97c78fdcb2fffff256d5557d624d7cbcfbe3ffbb4096c01401c0cfff7fffe1fffd702de496de00bf44bf093b61fe28
  | 2, 9 => 0x8fd21fe921ffc0cfff1fffebfffa182087878e889200000828202200efff725251556d8fdb7fe921ffed06d200000155408fd21fedabffd2
  | 2, 10 => 0xdf3cdfffefbbb6cff61ffb61ffc01efbefafafffff1c3087878f98921e38c7878f99b6efff7ffb71ffed3efbf7979fddfff9249b7b74aa00
  | 2, 11 => 0x7e7df797dfd9ff182087a7ae8a9244be093fe1fe3006da400001556400000da920aa80702de016de003fddb68363641e0006db400001556c
  | 2, 12 => 0xe5bf197ff1fe384004083860220044bf693fe1fe3d1e38c7878f99b61e38cfafafbbb68fd21fe921ffc006db600001556dedbf1ffffbfeba
  | 2, 13 => 0xfff69252555540efff7ffb71ffed1228c4868f81b6182087878e8892ffffffffffffff8fd21fe92bffc2efd61a78717740182087a7ae8a92
  | 2, 14 => 0x1829e7878e88bfffffffffffffffe14538787062491e39e7878f99bf1ebac7878f9db626db7dbdbbffff1efbe7a7afdfffffffffffffffff
  | 2, 15 => 0xfff69fffffffd2702de016d4003dff3cdfffffbbb606db600001556d702de016de003f1cb287878e9c921efbe7878fddffe1c73878706649
  | 3, 0 => 0xcfff1252415568bfd29fe93fffc28b4016c00001c0a9001ffdbaaa9266ff7597dbddfffdbf97d7dfdcba22497dbdbbebffeb6d7ffffbebff
  | 3, 1 => 0x6db600001556d1828c7878e88b61efbe7878fddff8b401fe921ebc01ebacfafafffb6fdbf9ededff4ba8fd21fe921ffc006db64800b55ef
  | 3, 2 => 0xab497edc9be1ff5ebfc797cfddbef9249ffffeaa929ffa97c78fddf210008000040000ffffffffffffff1ebac20205552406db600001556d
  | 3, 3 => 0x1efbe7878fddff1e38c7878f99b6f9249ffffeaa9266ff793b71ff6dfff69fffffffd29ffad6c68fd5f6e1c7387870664944bf093fe1fe38
  | 3, 4 => 0x8592196921fe001e79e7878f99ff5ebfc797cfddbefffff25255556d66df683871776da1403868302241ffffffffffffff9ff29fefafffd2
  | 3, 5 => 0xfffffffb75ffed00000dadaaaa921e38c7878f99b67a6dfe9edfe1ff44bf093febfe3afffffb7b75ff6d1e38e7878f99b7dff69fffefffd2
  | 3, 6 => 0xa9001edc9aa0921e38c7878f99b61ebacfafafffb6ffffffffffffffffffffffffffff22497c9c9be1ff300080001e000204920dadaabe92
  | 3, 7 => 0xddbf9fffeffeba8fd21ec801f5c006db600001556dddb68343441c00dfffdb7fe5ff7c1ebacfafafffb6e1443878702241626d7c9edbe1ff
  | 3, 8 => 0x22497c9c9be1ff1ebac7878f9db622497c9c9be1ff600408387022007efff21255556dbfd2ffe935ffc5e7df705051556de1871878706608
  | 3, 9 => 0x8d921fe921fe801e38c7878f99b61ebacfafafffb6f9249ffffeaa923000e000140005fb649ffffeabd222497cbcbbe3ff1ebace8e8ff5b6
  | 3, 10 => 0xfffffffffffffffffffb7ff5ff7d26db7c9c9bf5ff0492000000140081000040000000efff7ffffbffffffffffffffffffffffffffffffff
  | 3, 11 => 0x7effffbffffffffffed7d7dfddf644bf093fe1fe3800000dadaaaa92000004848a0092bb40f6c01e01c71e38cfafafbbb63e79ff9f9ff9ff
  | 3, 12 => 0xfffffededff5ff22497c9c9be1fffffff25255556d9fd29fe925ffc0ffff9ffffffffabffbffdf9ffdfffffffb7ff5ff7d89001fe920aa80
  | 3, 13 => 0xf9249ffffeaa927024801254000040240dbfeaaa92cfff1ffb61ffe8fff69fffffffd2fffedffffffff69ffadfefaffff6ffffffffffffff
  | 3, 14 => 0x74bfe93ff5fe3d069b400001552cff7dfffffffbfffff697d7dfddd2fffffffff5fffd9f78d7c78f99f6ffffffffffffff44bf0117c1dc38
  | 3, 15 => 0x402d0016c000389ffadb6fa5ff74702de016de003f000004800a0082fffff6d25555ed9ffadfefaffff6fb6dffffffebff89001240000000
  | 4, 0 => 0xffffffffffffff06db692921ff6dbb40f240140145fffffffff5fffdff3cdfffffbbb6fb6dffdfdfe9ff00000121200a00ab4076c01a01c7
  | 4, 1 => 0x78249fbffeaa9226db7c9c9bf5fffffedffffffff6ffffffffffffff9f38c7c78f99b6ab497ffdbbebffffffffffffffff0009600000002d
  | 4, 2 => 0x810018682022008fdb7fe921ffedffffffffffffff00000000000000f925bffffeaa9b40240dbfeaaa92fffff25255556d663c5dbffbbbb6
  | 4, 3 => 0x182086868e8092f9249ffffeaa92ffffffffffffff9ffbffefafffffffffffffffffffafdb7ffdbbffff3efbff9f9ffdff0e100fa921bb80
  | 4, 4 => 0x26db7c9c9bf5fff9249ffffeaa92ffffffffffffff66ff7c9edbf5ff00c32000004449dfffdfffeffffe74bf893ffffe3a602d6016da003f
  | 4, 5 => 0x48a001256ffe00245556dff3cd252551124626d7c9edbe1ff702de016de003f7e3de797df99bf402d093fe1ea3802406000000145
  | 4, 6 => 0xcff61fffe1ffd004920dadabfe923efbffbfbfffff00000dadaaaa92ffff9b7ff5ff788f101fe921bb80fdbf9ffffffeba9b68dfefafebf6
  | 4, 7 => 0xbb69ffffbfebffff3cdb7ff5bb3450248002440000bf38d7c79f99b6ffffffffffffff600400105000008fd21fedabffd2cdbf1fffe1feb8
  | 4, 8 => 0x600520105000099f38d7c78f99b63e79ffbfbffbff5ebfcfbfefffbe8fd21fe921ffc00000000000000066ff7dbffbfffffdbf9ffffffeba
  | 4, 9 => 0x18208fafaeaa92bb00d6c01e0186fffffededff5ffffffffffffffff8fd21feda1ffd0bb49fedc9fe1fff9249fdfdea892ff7df25255516d
  | 4, 10 => 0x6db6121215f6d60241012500000702de016de003f89001fedaaaa92afd23fe931ffc18f921fe921ff8046ff601241556da1403dedbaaad3
  | 4, 11 => 0xfdb69ffffffe92bb49fedc9fe1ff000000000a000246ff601241556dffbfd25255552c7e3cc797df99b600000000000000
  | 4, 12 => 0xffffffffffffff50248002440000fffffb7ff5ff7d1efbefafafffff00000000000000cfff1b7fe1ff7822497dbdbbebff726dfc9edfe1ff
  | 4, 13 => 0x4920000001400fffffffff5fffd00000000000000afdb77d59bddff50248dafeeaa92afdb7ffdbbfffffff69ffff5ffd000000dadaaaa92
  | 4, 14 => 0xffbfdfffffffbe1e38cfafafbbb6fdbf9ffb75fea8ffff9ffffffffaffffffffffffffffffffffffffff9f38d2420511249b40d6c00e01c6
  | 4, 15 => 0xdffedfffeffff606db600001556d8fd21fe921ffc0ff3cdfffffbbb60009093da1ea3858248212440000fdbf9ffffffeba00000dadaaaa92
  | 5, 0 => 0xdadaaaa920000002020020044bf0012415428efff7ffffbffff66f61dbffbffd2ff7df7d7dfd9ff06db600001556d7efffe9edff5ff
  | 5, 1 => 0xe34d7cfcfbe3ff00000dadaaaa92fff69fffffffd220001dbdbaaa9200c32dadaaeedbf9249ffffeaa9222497c9c9be1fffb6dfb7ff5eb7d
  | 5, 2 => 0x600000000522cb7c9c9be5ff1e38c7878f99b60082000000040006db682821776d000960048a003f0001200000000900000121200a00
  | 5, 3 => 0x54b6800244140099008361240a0022497dbdbbebfffb6dffffffebff624d7c9cdbe1ff9ffadece8ff5f646ff6dbfebffffa7db704011556d
  | 5, 4 => 0xfffedffb75ffe4ff7dfededff1ffffffffdfdffdff00c3282820664902406dadaaabd7ffffffffffffffffff92525555687e3cdfbfffbbb6
  | 5, 5 => 0x49b092921fe28fb6df7d7dfc9ff04920da921fe80ff7dffdfdff9fffffedffffffff6ffffffffffffffffffffffffffffffff9ffff5fff8
  | 5, 6 => 0xc32000004449702cc016de00368fdb1fe921ffe80249600000016d049b081c81f438fffff25255556dffbfdfffffffbe8fd33fe921ffc9
  | 5, 7 => 0x82820220000000dada0aa90fffffffffffffffffff25255556dff3cdededfb1b6fffff25255556dffff9ffffffffaffffdffffffffe
  | 5, 8 => 0xfffffffffffffffffff25255556df9249ffffeaa92ff3cdfdfdfb9b6bf79ffffbffbff26db7dbdbbffff7effff9fdffdff04920121201e00
  | 5, 9 => 0x443c093fe1ba30bffbffffbfffffa1c33040104449
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 715 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 715 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 715 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 715 then wireAt i else 0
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
  | 5 => 64
  | 6 => 1068
  | 7 => 2227
  | 8 => 495
  | 9 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf99ad765f69ba57cd92616e2d5976a9bd2bbac08c2b8ae0ec1a34631c15e652cbf95767abe7843c1b9b6e3dfaee65c10aadd583e98d1bd7a9880bd3d95ec766b8f90edc48c57d6168880cc12867c16c28480c63983f8b0887f3c60477d4f84c87b2f0be46d5fe0836d2915326b4a3af26ae76f1061dec4f75edcfb965e65e9d4494384f148990a60475cbfbe43ef79d443cfeff33d36f8833cf59fa73c735a3d3bc8d1f8317bbc50309c43342c8878552a6d7b3729afd3ce26f2ed6a26be615e2276edc81fabac5e1b7b89991aa872891a922c74122f6a3b0d64aad60d2e9dc80cc67e930c9d999d0b77cf2f0830d45e046467700448486503d2847b02e354b5
  | 6, 0 => 0xa0a894309d61b6709bb22ae09a9f761099596f7097f4255093f3b14093a5cff090ca4c608c070ee08ac8edc08816f3c086a4e2a08620bbc08555ed8083d1bc408393fcd0836e2da081dc83407fe25ca07f0940f07dd4fa807d0354107c903990759b96b0739116d072745c906f342c5067eff1d05fcea2e048b60a6046b70fe04686324043b31770434951c0434619d03a9ed5e039208d6038389af035acc7f02e58f2b02dc66c6029fc0b9029b3eb6028c2f0b022416c00206798801f914f50188848701762c51013413bd012e631901137e96010c7f3d00cc359400c2068600b936850091daa40090f864006237a8005988590029ec790010041b000b2702
  | 6, 1 => 0x1495e02c1461d1371459b9381432438d141b932f1409e7db13f2ead713d34fad139600c913810b82132a2667131cc85013184b041314630812e6d3e6129e81c31263f20b11f3b8e9119b4b46118852b31182c6e9108f71811002c0520ffb10dc0ff5ac130fb71aff0f5d3dff0f39231c0ee7643e0eba320c0e92a4140e33c7b90e2a1d980dff31450db32e660da501c20d6b472b0d65a5dd0d587b960d2a11440d2510460d164cff0cf526210cea3ee90cbf6fd10caedf080ca127790c891c590c5be1980c0e0fa50c0bba520bd8f39d0baa2bbb0b721d240b10de740ab1918c0a799a080a72df130a6d209a0a6805b20a5e03e80a5a9dcf0a33c9650a23b107
  | 6, 2 => 0x1e5d01b71e215ac11de8a87b1db2fe211daf23d21da2a57e1d815c911d59a2a91d4a39ee1d2defd31caa7c901c89f04f1c8889631c660f9a1c61fb111c5648141c3f04a91bf526571b6871e31aed1ce81a97ec0a19f541d519e0fc1619a4c687194826e7192dc7d31924c7e718f8154718d6b6df18af80cd189b0450185ae160183d5a6b183ccb26182be3b6181d39c517f3507217ba9f9317ace86d17802805177bc70917744cf8174cb2f2173b34c8171143c116d5950616597d23163ee1681636356e15f8f7bd15e6266715d6a1e315bc7c0e157d9eed155c002a153dc90f153829cb152894da152137ad1516ac91150644ff14bd3f9514b3ba6d14a11d0a
  | 6, 3 => 0x2aef28452abf02332aa6546e2a54e8af2a27da512a1cd32229a44392294cfc67294b3d332884ead1282d00c6280f6f5627e4956727ded557277677932758d89b26871db62684ecf62608ac4425fe2e6a25fa3fed25d5e7f3254f9c342527ced424f7fe9d24c2625e24b8a0c52479786d2472ff642469a97b244e17762402d8e523d8eb8323b277cc233ed35a22fa0ce122f6cc9722cb4d0d22c3483722afdc652251e2b72243b2fa2213efbf22057d7b21f40ce021615074212c52542110947b20d921aa20b3056120a6edd1206cba951fe5a0601fd528dc1fced00d1fb935101f849ddd1f72f2ff1f3c3cb11f28f7d71efeed471ed347951e90bd9f1e6099bb
  | 6, 4 => 0x33914c74338dc01b3342e2e6333c7658332ee49d330110fd32e3492232b615df329e42293274446e32288382322057b63204226431fe9b8531fd177f31d995e131c92e9d31bf7a59317562e33117702030fcad7c30efa4b730a7f79e30865a17307fd5a4306c068c305bb512304644a5300d79e52fd1274c2fcf65772f7187642f2c6ffd2f28a87a2f1607bd2eee73662eb35c6c2eb1aa0b2ea6c05d2e4557242e29dda42e0c16642ddb3bc92da2fb2e2d7eac952d7859662d676a9a2d4a21b42d42f9ae2d15f4f82ce177942cd85ddb2cc191602ca7cc942c9ef41c2c6de4ae2c310d002bea90672bdfacd72baf016a2b4fd7bb2b28f2aa2b00ec7e2b005eae
  | 6, 5 => 0x3d7b1e3a3d6e69073d5352743d2ed7303d279ffe3d0c85373cee85ae3cccca933c1244713c0a0b453bf2bab23bcc4b8e3b84ba383b7fa9e53b45c1bd3b44a0cd3b3709243b0447133afb57d93aefc9ab3aef136b3ab99a733a8d85f33a17de9b39b2d81e39a190d6397280993932ec553920a1ed38fab25f38f34c6838d4e1af38c729eb389470ea385923783808868d37f3db91379525d7371fff31371275ec36de1e2236c7c34d36a6dd22366e59d6365ad9b73627373536170668360354fd35dfcd0335abd0f235885f3735823129354f9b2435389f9735038bc634b1b3d934ab51283486b20e34815c3434666b693417365833e1110033d88edc33a189d8
  | 6, 6 => 0x4a22f75249eef86349e5b89349e3d69a497e06634971ec70494d6eaf4949c612490936b048bfad1f48893a7a48766c384802432547b74cd3476607f84701a2b446f7ed0446d78ad646b6d1e4468e7d44468d23fb468652ba46175dfc45eb319d45c9a08d456b353044ef376344cd1eb044b1e9d444867775447ce3554459c9ea443e78e943c4a02d43b78a8843aebfc643a34d8642e0aa8742d51def4263215c421e5f3742117de641826078417a81cf4126cadd40f3410940c8f13b40bf34ea40bb4bce402e56613fe34b903fde26393f8916403f7e6b503f313b653ef2b3803edbd82c3e94c0443e90df733e7522173e1d34483df392da3df1fc733dcc21b5
  | 6, 7 => 0x581d3e4f57c40f8457c31a08574d485456e350e8566c71ba564852af55f2918a55d9972d55caf96055a88e4555a052385511616d54fb75e554703f9a54083c6f53de15c253cecfb753922cf7534806545346578453394d395255fe4f52316226523042ef5216040d51f9919851ee1b5d51e6ea1451b439c451551b20514df4e05108d17e508cbf0e505bfdf15010d6ba4fcdfcf24f2ff3c24eb451ef4e81a1aa4e709a064e4f4fa34e3b60b84e25396c4e1594024debc70e4ddec60e4dbc11344d6c686d4d56b0b54d4c66a74c73db3b4c58a61e4c2492944c01b7b94bd6da334b7caab04b6882954b5fbc0e4b4d31944b0e58f74b093a034adf62b24a8b106d
  | 6, 8 => 0x67adc4356724a55566e23978661467a164eb439a6452bb5163e8e7d0639eb8fe637e0170635783f26327452262d8cb5d62c31e43628562b1623677e9622686b561da81d361963c7861957752616ac2cf60c081b760af2cc860804f1e5fd7becd5f84a60f5f7bce595f645f245f15ed155f1271f25ed1f9635ea19efc5e29680e5e20dd425e177c725dff2b7d5dd275755daae2ad5da858db5d97b4845cec54675cd1fa5f5cb0f37e5c2f64355c2df5455bec13055bd803335bc4aaa55b8168075b7312615b5212b25b1f2c0e5a5c0a245a2cc3f459f16d3b59d9829b59c795e658d7c28958cf671758b2cdaf5890b81558814a3c58705b7a584f6e465841fc0f
  | 6, 9 => 0x7382d5ee73706ce473531b4b7312237a72ef2da372e5ff95723ff34271faf6d871f73ee371eb314e71b8b9ee716db0df7151733f7069dcee704754b5703d6bca7020915d6ff14a9a6fcecbca6f3022b86f04afa16efec4146ef5db166eacdeca6e4d8bd16e498cfc6e45edc26e2657906e22e1676da70e656da6ffd66d89a1566d668f116d601cda6d55df3e6d322db86d20b6cc6ceb68816cca8c826ba22ebc6ba13b986b52e6196b3263f16b2ac9b66a9f84506a959d776a7da2d46a10d72669f873bd69904ec9698b9c6d69665862694e741d69389c0a69374e3568e217c768c3672368af471c689eda76688c918968621d3f67ea1ea167c8ca4667ae2a06
  | 6, 10 => 0x8272df2482435b52823172d8821dfcf7819b4b0881891135811ccf1a811c0c2e80fc692780f5fc9980dbdf5c80ad4d1480acc6dd808661d7805659047f67776b7f5b88137f54654f7f5292427f04dc867ef403b37ed934d47dcaccc77dc700267dc37c4e7d88ebb87d4f1fd47d44ad657d27f46b7d19276c7cc2faa37cbb2acd7c983b487c63c4d37b699dcb7b5eaecb7ae169ca7ab6d2f37aa014097a6bdbfa7a388db17a2269da79e743ee78a8ae86786c39b4782b7f6f7820fc0e77f1366377efbb207793731b7741182076d70ce876c4582a76b8477b7692efcb7603a2dd75f273b175518df375083bbe74e32b4f74bdb4dc73b775f173a01967738c452a
  | 6, 11 => 0x90c395d290ba903490908629902d5b0c8fc0b3b28f921aab8f170df78f0f699e8ee07a6c8e1c90338e00af7a8db07de48d927a558d7584e38d5005f68d439bb28d18d4c28d1590b18ceac1a68c810a2e8c17a08a8c0b847c8b8de4ab8affaacd8ab2318f8aa6680e8a8c3d068a34f76c8a19a66b89d329058955db5888d60512887972a6885a6990879fdc6a8781cbe3875d8dfa8755af518706fc3b86c17ebc86baeae886ab1ee9869fb73f86050da1858dec308533db1884fccbd184d9857284c9baf484a0f884849e6070840a05fc83e60de183e0c2c683db047683cb4d0983c8de3483b6c93c8372bd7e8305193682febc9082d742e7828992c282771924
  | 6, 12 => 0xa34038c6a2da981da2d8c2dba1e8942ba1e1fa9ea1ca3707a182e1b5a11c608ba0e80946a03bbf51a0034d2d9fc7305a9f5088be9f4bb7529f20049d9ec9f3929eb63d339e626cf09e37f7f19dd91c739d8eef8d9cdd57e49c029e899bbbe39e9ba24f159b5bb1f19af07c7b9ac3ed139a799d4d99d1547799b00c5c995be1e19950f8339862b27f9833b31297e0178c97a78488979f3ed4978baf6a9763d4499714711d9700aca196e3ff009602e23c9599601b958c803b9508b3e094c1fdf8948b5811944258589401b7b193e598a6934585a692a9604392a4939c92a37a9f928ecd3d9272abe1926671a69203be1d91674873915b644d9120210c910ff31c
  | 6, 13 => 0xb547dc24b50c7d4cb48ff069b4576ebcb451dbfbb447f35eb4458a1bb4346eecb400acd4b3c98677b32936e1b2d0bf70b2c32db5b2a00218b28ea75cb22b98efb194ccd3b163ee18b13879cdb0d2ee23b0b62913b04e3721b04c36d4b03b1c5fb0366a03affea6abaf9e4e05af719ec9af39c502af1f1354aecd83d4ae7a07f8adbd5237adb52752ad333785ad14bd5facc407ebacc03c9bac420587ab99d814ab94a992ab8bfbb6aaf85fbaaab832bfaa83715daa7810b9aa6c74bbaa471a3caa45c2caa9c27285a97e30e6a93db95ba8fc3611a753d81ba6768364a65716bba61cbb88a6069ca6a5a2df4ca56f2ef1a564b6c5a5363430a4c3d7bca48778e8
  | 6, 14 => 0xca58b31cca1c25c8c9d5f620c970dd02c9683370c833decbc82e19a3c82d8d10c816b9b0c8008979c7fda7f4c7bb4417c77b2eadc74ac2f8c6da025dc695a64ac63e5f4dc6319646c5e7fe6bc5a453ecc582af75c56e8ce0c56a85b0c563420fc4cb29b1c477602dc422b908c3d6813dc2d474bfc18e4d32c12c16c9c05fca4bc050b0ecc021bcacbf958d1abf729952be6df4d0bdb14debbd2c0e3dbd2750a1bd15572dbccc3fbdbcc6528fbcc3f5f2bcbc907cbc9374fdbc8cc351bbc56107bb2650b0bab6ad22ba0e68efb9f439cab9ef37f4b96b02aeb9653685b931e345b83de0d1b810369fb7beecdcb7b15b21b71a3c49b6283d7cb5b53d47b55ace8d
  | 6, 15 => 0xe5f53474e323f28de242f70be1f4796de1abb9bde172e9bce0b2410be054cacfe04a2e0bdfc03d19dfbd870fdf8a50e6dda46f06dd82b20add1027d4dcacb3b8dbcd1d99dbc23e5ddb6ccb8ed9f9fb5ad9afbb96d9399ad3d8f6448ed878decfd851463bd833d92cd8022e32d8001714d7533556d5c841c8d5b6a46bd55f296bd4fe8f5ed46fe8f1d457124dd43a869fd38e7c74d3651719d2ab3a9ad2a2a2dbd2a224bdd2528ac9d1c5a1a2d1a7ff53d1948ab7d18e0737d1553f02d14882dcd090c928d05c9a6acfd4aa74cf994254cf330d3bcf094d70cee3930fce931fa6cdd1de6ccd97a4e9cd8d69bacd393586cceeb6e5cc488516cc10aa7ecb5df0d4
  | 6, 16 => 0xfe9f28e9fe79435afe3d3b23fe071c3efdf4a2a0fd03f230fcf71076fc697111fc42960afbb74ae2fa9321d7fa487373f94acfaef88e5610f871b900f8503fdff7b6f4d5f79af572f760f6a9f65a7f08f658095ef38ce635f36d449cf23f7728f20c17daf1d855c2f1d43c5af1924f05f183bd6ff1630055ef8239f3ef022395ee0895d9ed41d198ecba3d91ec837948ebacee1deb9e1ad9e92497e1e807bb1ee79951c5e74469afe72ded83e6527f1c
  | 7, 0 => 0x402104d03fca6ff03f28e3f03e863b503e0152903ddb4b703d42f3f03be42c303ba6ecd03afd08103ad58cf039e9771038d424b034c69850343f5940335143e0331cac6032ad7b0031340e6030e9c2002f5fddb02e65fec02e42d5302df9ee002dd53c802db817802d338cd02c57eb202a36d9d028e484802828f6e0265ec620260ba9d0233d5140229321f02232361020a3495020343d901e7038d01e36a0e01dfe0b301d1256801c0cf2f01b60d1501b3c5c5019520ef0169c292012f02e4012d94cb01271ba70122554d01189fc6010c7f3d00f26ece00d64fc300c5aea200c4fc630095b9cd008576e500252651001c45a100161144001528ba0007710f
  | 7, 1 => 0x8028ac807f8a01807cf1f6707c6446507a1618d07a0920907942f90078cc032078c515207852a5a07850d3207540f08074e4c280740f978073f35800735b008071629ba070b6e2706b6b95906b4747606a8a8770694c235068d4b130682030e0672c3e80634607c0626d891061f18c706094b0a05f6b71805eac08505e0f05005b8ad5a05b329cf05a43f9e059bca5b056f8ba10567fa5105640497054c0cbd0544cdf605406a46053805270533fba60532d23705050e0104ddb57304d4175504d064d104b97961049fe5830482adbf047e8d150472e2a8046f3483046cf47e045b3bb60451cc9a0434951c04297839042142730414a8770414247204048615
  | 7, 2 => 0xc10da480c0e0fa50bf7de240be15d200bd00f4f0bb355150bb25d320bac83940bab8f130ba5a4d20b8bbf6b0b7a8be00b7770420b66943c0b619aaf0b5d6d290b56d81a0b414e1e0b2ec5a40b236e970b0d46330af6227c0ae8e6460ae68dfb0ad79ab60ad0b8df0acc9fe20a941c060a8f71980a82aa110a75aa570a5db90d0a5a9dcf0a4b0a760a4a18090a2d480b0a0f27a80a0eeb570a0a89430a01adfb09d69a7109c8d28f099576da098a34cd097b206e0964659509618cf2095537f9094cec42093426e00931d263090b4afe090422d808f222b908a89c3908a584ed0895d51908915f04088ec9d508866957083dbb8f0828fed708147536080df7c0
  | 7, 3 => 0x109959ad10987933108cbea2107e292e1056c74b104dd56b103e1b85101cf3100ffd599a0fda3c340fd8b3870fc1a4240fb9c5eb0fb8f4c10fb89c5c0fa21c940f7d0cdf0f39231c0f2e5edc0f232de10f1faec60eedf3a90ee2931f0ed4fd100ed4b88e0e8ab2870e86711a0e7fee610e7b5b730e68f5ce0e5a0b6a0e499dbe0e4468b30e377fd10e26dbd90de1f81f0db6ae630db3a33c0db338d30d8147990d48f5a40d4180e80d3c03aa0d3a1d900d37803a0d359d660d31a8270d2f75e70d2ba0550cd494d50cd3e9650cc27f900cbb9b490c9328990c8fcf4b0c854abc0c76b2fc0c6b776b0c4098890c26e5a30c219a160c1de1fe0c1469450c11c00d
  | 7, 4 => 0x15554fd015522f7015303b88152b3c71150a5ed514e6f9fa14d1b9a314c1c47914b70344147be17a146907d9145fccb31425a526141f8fdd1410a821140ddc32140370d213fda56313f695b113f1bd2713e81e5613d0d22a13c54b9e13b13c8e13ad7a4213ac2e7a13a6654e139f5f97139e8f96138eec7e138bc72e134a27a713315a4f131cc85013181fe312ed65f812e4a74a12dd98a112b621211288b046128628ed123727b5122bc8a91227f09d1205328f11e2234011d6bf4f11c9fc59119a205711845c721168de381158bc8d1149fa7a1149f222113fcc38112ec5f5112b6c90111ae5d61100bba210f31c5810d730f710c9a57610ae3699109d794c
  | 7, 5 => 0x1bb5a1481b9b06e31b8f4bc21b5005df1b23c71b1b1313111af7262a1af0de741ac426e21aa0a2381a939d131a8dde0a1a76b50e1a28899f1a25ff451a2448241a0fd8341a09085a19f3679d19f1274919ed676819bfab7f19b45c241983ef5b195e483819324a891907eea1185ae160184e84e3182077a417f0077617ecd99c17ec8ed517dd2bad17c2485d17bee38a17bc20f017a485a017919cb617802805177ed454177eb6551772d462176a6ff9176707ad1714a0de16fc749216ddbd6216d1054216c4ecbb169ad4dc168319a41673e5761656f99b163c6130161b6076160913421602b10815c20c2115befc2915aaf6f515930133158342ca15653d68
  | 7, 6 => 0x2125b167210940e42102b3f420fce69520fbeb1e20f4c25f20e5768320dc7ec920d3d93220bd10b420b14afe206d00e32052a81c2051b98a202d96912013111e20044b421ff8840e1ff874121fce055d1fc846b61fc1b3651fa9b9161f98e3a91f90ec081f865e5b1f72fc451eceb30c1ebc9cbe1eb906901e9a33da1e82e74f1e56cbc31e3469b11e1b2e8b1e0c97d61df6b6081df400891dd9276e1dc7c5df1dbf2e791daf8ff81daa88951da1c6791d714dfe1d3526381d2535041d1a31a91d134ea11d0c61251d0839f91cf1c0e41cbc6c011cb356241ca711891c92106b1c7f660e1c37ab3d1c166f5f1c1160c61c02e4e51bfb65241bf541bb1bf4b44a
  | 7, 7 => 0x25a2fee725a22a7f259918d0257200952563fe1925613c15254384522539909d253426f5252e6d2425271dcb24f1d90e24d5ba0324cde72424cb8b5524c4815c24877c362484e1252472ff642461748c245634cc242a74e02425c477241f0d4c241a19e723f4b53323dff6a623bec9d023bab69823b78f482399309c2380f572237b121b2379a87f2370825c2363757d235dd3e723450ca4233fede8233bab092328989d2305e8be22f2275b22dbc8ec2294f133228dce74228611c7227061a4225dc316225227cd224a0743223fc74c2232fccd22272e9b2222da932217f0e521ff0c2e21f40ce021f0ebfc21d2836121c06e8b2195a69b21677a512161cccc
  | 7, 8 => 0x2afbe5a92aef28452ae6ef722ae3339f2ada82fe2ad2a9b42aca669f2a88612a2a7f6c962a6a8d172a4f4eaa2a335b0a29fa197129ebd86a29c950112968d97f295e95d32959a0af290dc98628e7b6a528e13c0c28e07b2128d4f63b28c3a7c328acf73c289b7f93289037b8285eafc8285080302841347c28405f9a282f002d281da14c28037b0a27e4956727ded55727c0bc9727c003a927bf8f0327bc39d02794709c2773e4862772c188273cfc3b273c4f3c2737a5c4273755502730f4cd2726dd472716b42b26d06c1026c65b7f26be4e0926b60929269d048526230e0926144d362613f6fd26099ed52608ac4425e2d44e25ce8def25c5d19325bbaabe
  | 7, 9 => 0x304644a5302a880b301c9a44300d79e52ff0c8502ff00c9c2fd90f922fcf65772fcef3112fc5b03b2fc1d2982faa7f832f9ebac62f7e31ac2f76da822f3d7c162f33f4072f2e2fe42f1c546a2ef590472ef501342ee5f83b2eb8e1fc2eb1aa0b2ea15e5e2e65c3952e2cb24b2e28a2bd2e1add622e11824d2dea309e2dd5e4112d9c7f642d6062742d1a98902d1928f62d189d522cfd4cb22cf45da32ceb381e2ce177942cd48a3e2ca863242ca409f32c9c92ba2c9c3fd02c8637172c7c11932c60eef42c54c7862c35d6762c3331482c16b4d62c13df762c002f4b2bf8c3742baf016a2b5379482b3e9fc02b3beed92b351a482b32a9b92b2a190d2b27727f
  | 7, 10 => 0x362670f83620a03036201820360a8ed035ef6b4e35db239335d192ad35ccf2f835c47266358f846f3578c84e3575458e35747c403572de9c3564cd08354c0f9d353f36783537df6e3535d36d352a174834d1c21a34c8134534c730bd348ee9a33465f32b3457b9423434cfff341c5d50340c055d33f5467333e033d933c1281c33c0d8fd33b8069c33b3dc6c33addc96339b920633513a603344a17a3342e2e6333c7658332ee49d32d3e93a32681bf431eb022d31da1a7e31c427d731b30d7c318eb2df315f0dca313272c43107d3ae30f28d1230ecf62730ec4ec230dec58c30dd2abe30da716d30d3ff1530c9794130c2219f308ead5a3074800e306461c7
  | 7, 11 => 0x3d4d45463d35d18c3d1bc8603d084ce73cdd86b93ca9a0453ca233863c9e943e3c6d2fe13c6977bf3c5fea2a3c4b2c0a3c1fe1e43c08061b3bfab7943bcc4b8e3bc01a9d3bbb8b303bb15d483ba453603b9517d93b6671ed3b62a3043b1fa0fa3b1412993af3b0173aefec363aeab5b93ac456db3ac02b873a99cd023a987e5d3a8d85f33a7d2b673a6372fa3a4c71633a46f6ad39c2e4c239ad638a39a6440b396ef267396ea307395514e4394c1bb53928b26a38e99df938df448338c12eb938a997b93865c14c384d86bf3849566837f723b837c08b4037808de0376a4f69375c328c37410a9537401381371fff3136d40a5d36817d763661bf253627adec
  | 7, 12 => 0x41da85e541d7fe4d41d3439141c3487d4197cdb14184918f4183d824417ae7e74177f9114173da3e4156fa7441553fe3414e70624100b1e840fd5c8940f8462740e17c7f40bd4a3540ba3bb340b7d67f408d53e2408d440640811af0407d5bb2407b21bb4028b102401f2b8a400b1532400015073ff4e9a93ff414543fe1dd833fbcee743fbb12fc3f9fabee3f9cafd83f9c311d3f96f1e83f8bd5363f633f803f5b35893f4d583b3f313b653f06abd23ef2c9303ee60e733eca17bc3ebf5c103eadf8b13e9af0b63e81c75e3e5d1fd33e51fe3b3e4848ff3e41d5433e4191e33e4085f23e256bce3e2424c43e066e433df657a43d82a2f13d5db2783d4da06d
  | 7, 13 => 0x47b9f592479295b9477912bf47594c1b471f50544712418846f3f1d646da15bd46b0993046a5aa934687337a462698db460067fd45e42abb45e12de845dad0f345d63c9845d1eda145be105745b6924c45b5059c459ded53459a7aba458c1b08457ce1024566e4914566213445661be64561370c4559b20f452bb7f645256a4c4516de6e451526ee450d58f644f42c9f44f0fb4f44e3171544c1894744b0b53e4488eff644867775446609b64460ebc44430796e442d00d1442c5ec643fb4dfe43f9671443ce667f43cb05f943bdd24743a5743a434d0023433fa33f43327a6c42b870d042a809fe429786a64266f78e4258c7cf424b72b2423f8f0e420c670b
  | 7, 14 => 0x4c9ad3b34c93aeed4c8d80f44c7f88724c74d9df4c3d8b974c2f80744c2f2f0b4c068e574bb6a0f34bafb81c4b9c124d4b92cec84b8b4c2a4b60c5b44b4480574b2460544b0d46544ae809a44ac781234ac0a4ab4abb17904aaeca474aac3dc34a93fdf64a4cd7ba4a40b0044a30c4714a2947ba4a2198354a07b3f249f0e48f49e5b89349d837ae49c137dd49b8a9b249b6faac49a0cb71499f41ff495faea7494f1930492a2f2d49066e924902b95548d5dd5b48bfad1f48be36e948ae4b2648a98b88489cb018488b4d57486c40614869a69c4860daab485e935b485d290d4831b49d481091ad4804f0f947f6f31247e5621747e1b50647cd22e347be9790
  | 7, 15 => 0x52652dd55253265052368d015216986551e1ba9751d54e5151d37fe3519bef9f515d072651529dc4514047fd513f899f5109f32650fcb6f250fc017750f73d0950d5816650d022c950af841c50a37433507c18da5073a02550628ac05047ce8950429db5502eaa455013ea854fb801f14f441adf4f26c42a4f1775264f0819274efc444c4ee29ddf4ee201a54edbdb8e4ed160d14eabf50f4e7e3e764e5d1adb4e5aaf8b4e5a8cf94e4db1944e3c11704e31041e4e2ff7f04df19fb44def43ed4ddfac4c4ddc293e4dd9ec3c4da171e74d6e1b0c4d6d7cb44d2885244d20604a4d121f5c4cfebf194ce720e54ce2a00e4cd3f7294cb7d81e4caedb654ca53e9f
  | 7, 16 => 0x58b5a95e58a7d39958a7c81058a5bb2858a0143c5896b7bc58871ddb58814a3c5879cfdf58612ef1585d731c58405d04580aba2257f84be757d412c657c41e7d5789f01b578258d057682afb575e4b27571af9ba571a96485710d06856fb2fd856f3747f569515865679d043565a3d77563a363755f8209255e7a0d655e3586255ca845455a9241855825803557784d6556da6c7555e780a55440dc2553eb09b552ed3b2550f9dbf55073dee548e179a54617bf954566bc6544daeb953f8e5f453dc75bd53cecfb753c3f8a453bbb74d539e25065396906b5396465d53878570533d603a532e9218530dd69552d27e1452bc8da352afc25752996d67526f455b
  | 7, 17 => 0x5ed0c0195ecdf1c05ecc6b4d5ebfc50c5e88f3ec5e7bfcba5e7b8a525e4f53365e4e7aea5e4644e35e1f89135e10994d5e053f7f5e0044cb5dee6b6b5dd275755d068fe35d05a0265d017f515cfb27405cb2738c5c90af7e5c6324015c47f1045c2df5455c2c90b25bef64405bc4aaa55b8b47325b3f96d95b3254e55b212d615b1760205b04eb6c5afb41155aed0b785abbfee35a9fbe915a96d7c95a7dde415a7c05d15a69bac65a656b815a50f5d35a2cc3f45a24f22f5a0f56b159f2bc6659f16d3b59e3aa5b59d8d2e559d2e09259cb464e59cb15b459bf3e1359b0e45a59a59285597460c8594533395943b16558fc930758f9f4ac58ec85ee58e7d527
  | 7, 18 => 0x668c78806684cbfb667cc29c6658320f664bccff66484c30664278a86608c41365df9c01656b230a650c780064ef0a7e64ec927f64df374764ba9d1364b7656c6472a5f86438425e63ff7f4763e8e7d063e43a6763c6203c63a5592a639d7a816397fc7263965c286383c8326336422f632afeaa6306cec262fec6b962d575d962778cce6271ccbe62415fa361d9161e616dfee361597ca76151516d60fd5a8260dd91ac609ba710608f0109608a602b6061a65e605c2bfe603482b5602ebcf1602bde886013f455600e0d0060078b9c5ffed7895fe0e3785faaa4325faa2c4f5f7d4ca35f71edf25f66e6445f35ce335f16df6a5f084a655ee0e9d25ed1d7c7
  | 7, 19 => 0x6c0ecbaf6bcc8d236bc738476ba70ca76ba0ff156b9d21576b9b9cb66b8826616b78b4ba6b5844706b3af8516b3017626b298e046afb3f026aefe1a56ae458686ad97ffd6ad963c86ad542766ac0678d6ac0491a6a8daf246a7bb2e16a61a2966a03c48169de091c69ced13669be6e3d6998b7a969904ec96986998d696a7a8269658b74693e0e7b6930df5d68ddca6368badc8d68a3fc9b689777d868883648680e2c4468025c1d67fb7ce467d44f0c67bd3c8767a5dec467a06a60679b211f67977d716793dcd06776708767712c07676cef0a674f3f17673d759c6722ad0067209e4367108e52670425a966e46e6666cfefe166c5605c66bf5f9366b98141
  | 7, 20 => 0x725b8f8c72581e897251af63724243a3722f6230722b99a171cfa26f71a8d4f07199924471541dde7114f9d6711403f8710fb16270e551cc70e541f070ab15f07098f8c170827fab707dcbb870767187702759d9701f57576ff14a9a6fd9346f6fcecbca6facf3ad6f93c2616f8f93f16f6d0f5f6f43ea976f36b6b86f28c94c6f172c546f0a6fb16efc04706ef5db166edf7c9c6eb17b956eac48236e6dbd796e6656486e42516e6e3d60666e22d0096df9a8166df1abd96dc839ec6dbdca856da70e656da5f5c16d7663b46d5e6aec6d4f0de56d025b646cfd717f6ce729ed6cdc10756ccddb9f6cca26066cb4bf456cb455396c4a4ff06c453e1d6c3d6c83
  | 7, 21 => 0x79fc07f679e087707976ef16795af5387941415e78f5751a78ec302a78e4f5a278ba6f2e789627c67887bc037881ab047862d689785978f0780e15a17806e96477dfd53c77dbdffd77cbd18277af7d4477a8faba77464bf5773a9c7c772ed44576fe0e0e76bd979876bbf7e376a6eed27689f416766a83c4762971fb7607a4ff76010ff075c5f8b175b76f1575985b987590c5d1755e1631753c1a057529fb5774fb6bb774f8aee274ebb28b74d9cfda74d2faa674730a657440f117743129e87419a07b740bdf8c73c4e757739f2b39739d6ef273964a89738b1b16737778e67328641773241c627310265e72b32e9c72ab5f4f72a7aeda727f377572672779
  | 7, 22 => 0x804dee4d80362b40803070bd80231ba0801b2c617fc3913f7f7cb5047f68fc7a7f5b88137f4a638f7f295a5c7f18940b7eee8de77ea0af847e9f37be7e9e811e7e9642097e151cff7debd82b7dd7bdf57dc3c7c37dbe7f337d9e80da7d87c3987d87996f7d6ef37c7d6e9ad67d3d964e7d315dcf7d291a647d1bcfb67d0c8cbb7cfb3c127cd3c63a7cacf5f97ca027e27c9f7e7c7c7f02d67c6b304c7c53f06c7c3a52057c2e85b57c25581e7c1ebfe47bd6da417bbdc1c07b7c8fb07b52ee217b50240a7b4243517b36f6787b3657e27b34ee347b32e8af7b2874407b103aa87afcd7057afac6a87acc2fde7a6bf5b27a32e6c47a32d5017a2269da79ff9878
  | 7, 23 => 0x86c9f9208687ba56865f7def861a858285cf5b4385c3ded685bbaa0485b2a22d85a4cbd185a3bc0f859d96c685839d3f855d1c4484fccbd184f3169584f2d5e084eb872d84df166e84b1beab8488c06e842dfbd9841e33b9841cbaf984135e9583f6625883b8206d83b6c93c83b31a7d839c01628366508483659e1d8363c3f6833dca22833c7e9483079e2782f711c782d742e782ca2daa82c9e5be82900703828b485b828ac9e382656536824f20f6824705c4823d0f538236f38f823301eb81f9a18281b1e9f881957b35818890e5817150838148b617813e6f728130b74080de33ee80db4ead80b69e6580887b448086b7e68084d4d28080ab1d8077f719
  | 7, 24 => 0x8ee6b5b58ed938fb8ed4acb68ed3aa658e9c58c18e902fad8e4b49138e032ec18de7e7f48dd8b1cb8dbecb828db72a9c8da850658d7aed198d40c5ac8d0a84aa8ce0caf98cd297818cc5f13f8c839dfd8c7cbb378c6c5e0d8c6c29718c5fd6378c095adc8bf682a68bb2b8e58bb1328c8ba664528ba622f48b8bc8538b6d2c9d8b3625d88b34a47b8b226ac38b2008838b1cd1a88af1b6418ac1d3288ab8eb818aa2abe88a65f2788a1656d289dd480289cccd328983c00689284873891c294589148cd388ddb23a88d6051288c8f86088c3bb4f8820d2418812e91f87f2185f87db306f87d4a50f879112a4878ce9308787c23787276c6e8726336286de67ba
  | 7, 25 => 0x95c7433b95b46faf9556de689556175c9553881e95522fc3954c1bfa95290c0c95225003951f691794ffe11f94f0f1fb94e8795694dbd1b494acc9529492ddb294603ffe94279e1993da0a2093b3d8f5938b73e2935399559350940a934f2dc49340ec709323bdfe92dc81ee928ecd3d9279fe0e92352ad99212d16f91e1923691dab36f91d7069f91d39d7891b629f491b41eab91869cbe917a50eb9132c803911bcb6190eb9e8f90dec3a290b665a890b4fd3590a4109a9094369190880b65906c05739069bdfe9063d3a49036f75f900e35ef9007e3a18fe691558f90b0078f7bf8f38f70e3568f69047f8f533e868f2f8aec8f2d48e08f295bc48f215ec0
  | 7, 26 => 0x9e05ebda9dfb40999deb9d439de491ff9da9a9399d47b8829d3e8f329d3df8079d1c0c8f9d14bd429d0f1b609cebfdea9ce503cd9cd5fbe69ca0aa3d9c7f2c819c14133a9c13384c9c0a3ca09bea9eb89b8c98c79b2dce579b2a611f9b0e75849af3a5179af07c7b9aeb76b19ac5bc769aa9e49c9a89c1d69a759f419a5e5fd59a56ee569a399e549a05b94e99fc2b8699b7a33f998e521e9986c4ba9972845b996bf05399675f0f995097ba99183873990ffb6b98f75e4d98eb5129989a6e7d987e4d79986e80b79865c5e9983d2b069811ba83980f33cf97fd6b5a979e95799754dd7a96fce5c69677bd2a9667cfd8961938649613053595feb81b95d69c05
  | 7, 27 => 0xa778c454a7764cf0a74520ada721479da71daad5a715035ca7070867a6983c8fa6365dcfa612076ea5f1ecc4a596fabaa566c168a4f84731a4e92ca5a4d4300ea4ba1775a4912a2fa4862226a4492d24a42ac53aa4234630a3dc3944a3d083eda3ac4ce7a33576f6a32d150fa317fe4ba2ed4003a2ac4ab7a26fa34ca21667e8a214873fa204a732a1f93736a19ac5dda1607947a15c9565a14856ffa13bd84ba13530fba11d5534a116a24ca10bf6fba0e18795a0cfbfc5a05bb1f0a039bc45a022680ca01eb4169f8a2bb69f8844ec9f7bf9f09f25690c9f1dec7a9f0dd7639f0c24059f0ae7949ed42a8b9e7937709e68ddc59e626cf09e60f45a9e0665df
  | 7, 28 => 0xb048b158b0316723b0154818b00c731fafe9653dafd59b76afbbda67af8ad50eaf7e5c2daf485126af359018af2bc6ccaf2022c0af1f1354af0a244eaee11953aedbeef0aec114e0aeacd1bbae732135ae49084eae43e66cadf473f8adcd7a96ad444677ad400959acc407ebacb391a9aca5b365ac88a6bbac72a514ac203c81ac08012babea86aeab94a992ab7e2dacab5944a7aac96360aab832bfaaaa4cddaa687f22aa442fa1aa4263d7a9ce7a41a9c34916a9b19c58a99d0106a9907e58a98d929ba9536d8da90886d2a8fc3611a8d53a84a8aceb64a894d850a888922ba86f31f2a862bd1da84a90f6a8255610a7e1d616a7e07051a7db6d6fa79c234d
  | 7, 29 => 0xb8e01286b8db78a7b8db3bf4b8db102fb8d47297b8a7f774b8997bc3b839de42b8388016b802dc33b8020f8db7eab95db7da88b1b7a98e0fb79ae05fb791368db7901f62b77e2effb7794bf6b749d50ab72bfc32b6f07ba4b6e2d1dcb6e02c80b6c9277eb6bfb898b63e8ff7b61a2cefb5f6083db5ca4c10b5ba85f3b5b77e2ab581834bb54a1540b523cd87b46b6fb3b46a8797b4603763b4265a72b40748eeb3c24a54b3842a74b3686ebfb33dffa7b33c1a95b2e61f3db2a179deb2a00218b27d87b3b275c1e6b26a3914b2454cc9b20383f1b194ccd3b1918fb0b1908a5bb176d427b172ef94b12e1caeb11cca9ab0c950beb0c74a2eb0b62913b08e6291
  | 7, 30 => 0xc58eebc9c58557c3c56636b9c563420fc53b428bc4cca2acc4c331fbc4b98e87c4a1a20ec48f4f70c4828b8bc43bc065c39b87c4c3753fb4c3583e79c3101f35c3016f00c2d474bfc2b65222c23da4f7c2084a63c1fd94bec1678ca9c124aa0ac11b76cfc10adb92c1009540c0e46e0dc0df4715c09467eac08ae272c01666bdc00b3d4dbfe3c775bf945e1fbe9f0fa5be937088be871248be5e60d4be390894be018efebdb59ca2bd569d44bcf03cf9bc7ca571bc4e049dbc3b9256bbfcd59abbecc5edbbe6e79bbbbb2494bbb4f983bb6bf353bb35131dbb245619bb206f11bae435a9ba8dc82bba47a138ba11faf3b9f6f76eb9baf3f4b9653685b954389e
  | 7, 31 => 0xd257e8b9d248728ed20a21c3d1cce4d6d0eb3043d0e6e6dcd06fa9abd062548ecff609b7cf8adf10cf2e0516cedaf033ce9c234ace846d20ce766a17ce43ae61ce328fcdce317d5ace12878ecdc18071cd6d5593cd52d7cdcce560cacc930831cc7ec6e8cc7a28d9cc684041cc414862cc32a41fcb957383cb89e404cb50d9e6cac05273cabe2c2bca809efaca7074eeca546425c9fb379ac9f8ee7ac9ad816cc95580f5c93615f1c90dcec6c8f6461cc8d2d539c87c4895c860298ac825829cc80e2f6dc7abb727c758fffbc75463afc734e136c72fa268c708d5a6c6fa342cc68acfd0c66da089c66c1ee5c64c00a3c5f87b2fc5d82793c5c0a9d5c5aeb032
  | 7, 32 => 0xdbbe3bcedba270bddb6dff49db27b5cbdaf3b57ddae32f7edad3c4a1dabcacbbdaaba938da6a175ada4f6143da2eb777d9fa4268d9c9b650d9c3afa4d98f9349d95b6233d8ed43cdd8c69522d841a5abd8316a54d8114742d7fdd228d7bd6d5dd7bcbfb8d7ad4458d7809995d74178ddd73f0427d71e836ad71460e3d6e2b88bd6d828a2d69eb6ddd62472c4d5e404bfd5d51448d5ce7f4fd5b41e40d55d9e42d4f0f799d4eb7512d43a869fd41e742ed4144138d40a27d4d3ff0dd7d3fcff7dd3cbe778d3c51035d39ec4c8d3818b95d3571d07d32319d6d31e59f0d300b4fad2f50777d2e08393d2d82b2fd2b37aa2d2a6e32cd2989cafd28da698d271ba71
  | 7, 33 => 0xef19bf5fef19a4d0ee8ca3acee894606ee28865dee18b783ed41d782ed27dc13ed26731fecf6989eecd30ed8ecb8c241ec20b13cec15bfe8eba52384eb9e1ad9eb406b8feae36aa4eab44034ea9c0e9dea8f881aea698b8eea40e8c9e94bd022e92497e1e91ae2a5e8336057e8086b32e80761dfe7bd6f55e78c552be73283d0e72b167be521b1c7e4966ad9e42ad462e41a242ee40862a6e36ea3a8e3412cc1e3154e4ee2ba2073e2b96760e29557f5e23ce90fe2096b8be183f5d5e10d1fe4e03bd2b0e01ea943dffb111edfbd870fdf138139dee4c313de80763cde6620dfde4dbcd2de165839ddd031a2dd4c907edcf66048dcda7a6fdc56894adc06615a
  | 7, 34 => 0xffff0634ffbf4028ffb3f673febb539efdf4a2a0fd6c070dfd03f230fc697111fbdae3c7fbce9b1dfb62f4eefb2e4632fab0dfb1fa25ad8bf995223ff9554771f8e9349bf82ca004f821a1bdf81aa65df7601a9af6b2b91df642186cf635a2a4f48e01d5f469dc77f3a1f4fef37209e4f36f07c6f36d449cf3337451f2f55546f2ac5dc1f2751edcf21939acf1bbfcddf198f40df183bd6ff1784439f165d328f1350785f11de759f0ef3257f0e4d49bf0857a5ff07522b8f05ab396efaeb364ef5fc13aef37a9a1ef34ff6d
  | 8, 0 => 0x17416487172371541703b38d16c885cc169f5cd914f312d414755aa71439cce413ec0a33133606d912a036a6126f593f11f546a6117fcfcb116093e11101c9f510eee49c10bcd6ce109989db108a8de8106602d20f970d4b0f88aeee0f1faec60ed133ec0eccb7400eb2ba8a0e532e160db6ae630d31a8270cf6d6570cda57470cd29d6b0c9500f20c5bdf350c11c00d0c041eab0b8bbf6b0b203b970ae68dfb0a5133e109c8d28f08cb2a3508719fb80801277907a389060790ca2a07852a5a076d9aca075d3abb07540f080626d89104e56c620499b2c10426a5410402104d0346c6ec0327c54502f5fddb019bcd0d0193adbd0122554d011dc737002f4827
  | 8, 1 => 0x2ff1212a2ee5f83b2eb1aa0b2ea7d59d2cf45da32c33b3742b7a0cc62b5379482aa9504829e93d17293de185292e66d9280d857f27ded55727d93e0027a4a97825e008592563fe19250036df24c4815c24923197244d7067242a74e0240356ad23937e852370825c2358f6eb2238b79e2232fccd2209c1492205790021d460ea21b4474221a9023c214b27412136416c20bd10b42075d0ad204508b5200eb3ab1feb40ca1fbe639e1f96edc61f505e561eaec2be1e21c84f1da3c2791d43fbd41d42c60e1cc1ea541ad3e37a1a52295d1a3039c41a28899f19edd2a919b15e681983ef5b196926bf18bc18ae189246be18097fbf1803566017c2485d17a485a0
  | 8, 2 => 0x47aec13b46f3f1d6465f78f845d1eda1455fb1d0452bb7f644efaef6449d41de448b584243cc4196424b4c7341cd32dd41a234a6417604ab411da5b7403d8a8a401f2b8a400015073ff1a89f3fd242ec3f9ad3953f643da43f1911403ef2c9303eb72f933e51fe3b3e0da1cd3d9cd9ed3d88f5423d7b1e3a3d0bb5b13d084ce73c5cd0913ba453603b9517d93b8c25f93b8834553b76d13c3b6b92a339dbea5039c95bf039559c2f38d4e1af386dc6753860df7e380b1a5e37fc88ca37a8b67b376a4f69368f6cac3661bf2536209e1535e8537e358f846f34d1c21a34bca48e33e83ed833833edf33513a6032c96d1e327c9e7a3263f9b8313507a63116eaad
  | 8, 3 => 0x63ff7f4763e020e4630363cc62a89ff761fe3406619f6a45616775856131850560bf4dc9604bbc7e6013f4555ff63ef25f6ce3e65eec2d245d017f515c8aa9605c6c86d75c5597f65c0fa18f5b7badac5ab5abb15a910ab558652e3d572b3dcc56cdce4e567ab1f456713ef9564fc878563a36375619d07f55b00d5b5516b86d54bb116253fc1e26538ed0be532b31af52d41b9452c6dafb52652dd552377d0751f0701b51b439c45164663951529dc450a840dd5046c4424f85907a4f1c75a54f01e97c4ef5be6c4e7e3e764e31041e4def43ed4dcff4e94d2f3c8a4be20cd84b43cfa04b36c4a04a258bc54a0c99e049c137dd48be36e9482cc71147e56217
  | 8, 4 => 0x84135e958302b3d681f4635f813745fe804dee4d7f2d59fd7f1e4fa97ed5e67c7e2a903d7dd7bdf57b7c8fb07b4367897a7938dc7a51c30479ff8fe978e9908978ba6f2e76e1ad9c76abcfae7673e45e7663a7c6764d3db5764401fc75a337077596bf2d74e1c74f749f06a7749a204b745985b3740279ad73be14ec739f2b397391a151735a86ea72f58c2c724ff73c72304299712a2db970e422b0706ffaba705b213270519bba6f1f7e7a6d97aec66ce0bd3b6c8cdfa26bf5ec266bbf6b7e6b58cb236af4746f6aeac5db6a20792e69904ec968c0f37f6874221a684ad96a68364bbd67af13ba679e3ab86722ad00664b1a33664a2e4d6608c41364d6e24c
  | 8, 5 => 0xad70b361ad1f9a1cacab5189aba98afbab2b8525aabb0592aa7319c3a9536d8da91c00b9a7de7870a77db8c7a643b4c5a42a80b8a3bebdf8a203df1fa185d949a184c90da0e18795a0bdc985a022680c9f574e1a9ee8568d9e626cf09deb9d439de491ff9d3b975e9c4dfd449c0a3ca09bea8a5f9b87d20b9b0e75849a8d182a999e3acc98a7fe43989ed4679839f57d97181da9964fc4fc9542aab194dbd1b49452b81d93a06ffc9301e1e19242763791869cbe913e368f90943691903af60b902d5b0c8faa1b9f8f0950aa8f0252678cb80d3c8cac4f718c5ba5cf8b3625d88a3f96dd88c3fb858899f1fd872633628646d6de84df166e84d0ab2d842625b5
  | 8, 6 => 0xd9e2caf7d80e38fad7fdd228d7c1c93cd69e5019d58f793dd4c65289d4034cd6d3ba0645d2b37aa2d277431ed0bc3a17cf54f589ceca0d03ceb7c1d8ce16f6e3ce0e84ffcd52d7cdc9ad816cc92fe007c9123a57c90dcec6c708d5a6c68acfd0c6579413c5af49adc563420fc5547d17c4cca2acc43bc065c3827a75c169a7a0c11b76cfc09467eac08ae272c060a091c02126d4c016ba9bbfd6d0e9bfa320febd95ab3dbd15572dbc64b401bbe6ae2bba84354eba47a138ba2b822db9daa94fb96ac126b8db3bf4b7eab95db7acf0edb749d50ab5f481dbb535655eb523cd87b3ef6d88b35ff266b141b29aafe37ca7af359018af1d0a4eaf0a244eadb8d1c0
  | 8, 7 => 0xff257e59febb539efe96364ffdf7bd66fddc089cfd1304b1fcf71076fbadfa39fba0a51cfb1f7172f9dd0963f9554771f8ec2452f8350b36f6b22f67f452118af36e4cfcf198da04f179c596f029aa86eecba126ecc677f9eab44034ea5d0618e9e3dfc4e95ac8b5e92497e1e8f3ed30e78c552be72b167be7125d9fe6527f1ce5685c65e4386609e3cc9162e23ce90fe1c02f6edffd34dddeae0fc1de7c5035de2570bcdccedae9dc5b1b28dc06615adb747efcdb27b5cbdabcacbb
  | 9, 0 => 0xf9554771c43bc065a0e187958302b3d662a89ff74e31041e44efaef6448b5842196926bf
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2000510000000038410000000000400054122020018207100001010288080000000008000000000000004091000000030040c000001c206000540e202c219264180620c5310c0230649906058c425083020028284101b6049120c02306298860400000000016229062980510c8324c00006a1024060035081204c620a8218132114324c0800001002030c5110d302862908698136085210c0000641804060000000003
  | 1 => 0x29884900001000388080080024404000080e200000004288180109420800000001c2040000006103002286490100148434808008680c40400520c52020000000002800c003880800a089040000414c020200000050818000000840c0086004404000008410200000090810000e04880000a221240000028062000000009081801004148000086a1840400214842020000009082000000184100086a184000035002202
  | 2 => 0x5082001054108000082814404004000e200000006408200141210808008401c400005110d2000028864901001080488080080014404005110d202002988290000015048800000018020800400c9200002908290100000008410000501c400001040e200001028090100108300808008081c40400310c52000001c091010010504880800a021240400531052020020a82101000810188000042908400000000e100
  | 3 => 0x21886900000c004880800628244000041406202001020910000081028800006080c40000001081040000042882001444248080080882404001040a202001a8429000000a048800008090240400000c8103000040510100006048800004200440400520c5200000004088180108008800000100c4040052105200000008408180041048808008a81c404000080a2000020086900000020488080003024404000280e202
  | 4 => 0xc07101000c104880000a421a40000314c4202001926410000084008800008681c404005044820200000408820010001880000a0a0840400314c420000210031000000004840000a0a10404002100e200000aa07101000410188080080824404003140a2000020203101000c0434808008020a40400425082020000c0710000140424800008000c40400214482020029884901001412108000084804404004500e202
  | 5 => 0x140310100094038808006a8244000000104100001022090100081038808006000c404004310d202001920310000084048800008081c40000000021050020086901000410288000064990404004200220200082091000000a048808000101c404003000a202002100910000100048800006481c40000450c52020000005082800020188000003014404004100e20200228011000011403880000a099040000510c9200
  | 6 => 0x20881000000184080064192404004341220000280869000010d008808000001c20a0043100200002008610000084048808002489040000210c020200000240800010c048808008681c40000430c020200202091000005403880000a021a404004500220200212071010010c018808002a01440000434062000020203100000c90288000086824404002100e2020019209100000940188080086980404000180a200
  | 7 => 0x1081000c5038808000018820000000c81000010a011010000040040800002102000000105100000008688100094018800008601c404004300e20000000600810000020440800000822000042406200000008288100000028408000000c20000250122000000084880000c1018808000010820000000021000000064880000000284000000210204000010c10000280629010000042440800001882040000081100
  | 8 => 0x21809100000c4038808006a014404004140e200002080510000104048800006280c40400430062000012a09100001140188080064024400000010110200212051000000040040000002182040000101100000006408100109048800006082440400000c9102000006288000000214400000010a20400000c1102000006088000000434400000009020400001041020008240901000c8018800008600440000000c5102
  | 9 => 0x18a0110100055048808004080c4040021412200001880910100015038800004281c40400310c0202001aa0910100094048808006400c40400214062000022a07100000001244000082014404001500e2020008207101000d40288000082024404003501220000208601010010d008800008281c404003140a202001920110000041018800008a00c40000214022000018a09101000c5300808004281c4000041402200
  | 10 => 0xd4048808006081c40400310022020012a0710000085048808004298040400410022020000024881000c4008800006201c4000021406202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x400c02050083c000e0180c080d0601018050482c0809050241007030140803010080200
  | 5, 1 => 0x814041302824180b01008020f06804240b060240a100200822000803c0a010101c1805
  | 6, 0 => 0x13090001912864000c1203032151188842191007c001e0007438190d86832180b8582a14
  | 6, 1 => 0xc0e40a381b8a86c181a8d04233190303222188c05e2e168b0560c150585215060a04427
  | 6, 2 => 0x251249015170608e182311488430c9085e4111900681d1f8f87a3c0a8605c3b0c0007418
  | 6, 3 => 0x2d0b8b2580a8585c5720938263c2b154a8190e94ca43826944a04f2705c9a00001309619
  | 6, 4 => 0xe874be652e19046000e8d832191398cc4610c8ccbc1d2208cc05f2f174b80500058705b
  | 6, 5 => 0x378ec6600000cc9c3b371b4d85433874180c061acd42f34800d06217060ce270c1987e40
  | 6, 6 => 0x3c000a4770c0743c213b0304a1830800ea0c109d0e652061c8760c2889c7625389103a70
  | 6, 7 => 0xc9501800289f4181e1b89ca418000605e7c3d80000181d144984e0c1e8f277000646660
  | 6, 8 => 0x4220c464e0b0603082289c0301e371050200199443080299b8d87f0c0501800201f8861e
  | 6, 9 => 0xc87430000ea3d1c8d0c064f08c11a2ce6514520ca2890a8b8302e44024440043a185485
  | 6, 10 => 0x4a151268206071240c0b88c181d208d818914800062280c09c3c2214064ce0c2c054d227
  | 6, 11 => 0xc26d36190c20d341d112652c470b260306b4b8584a38138680051420646c0c4b254a818
  | 6, 12 => 0xaa845c47341603ca012a553e2a1e05018362b93c081d33850006c129b13c9d4e0740a18
  | 6, 13 => 0x1994c542226950303d500642e2f52a90d6a3061d866160a071362f0ca200270510013a87
  | 6, 14 => 0x5499030a8218dc005a0c9a0b00c20a9c742411a08be000a004308d13a983238398642a0c
  | 6, 15 => 0x338cc30434a8c93e410b2a83219000dc700c0f1b818004e9acd6ab18884e038062a8862f
  | 6, 16 => 0x1721c18180ea715aac000cc1800360ec00970c800321e0c800ec3c0c96c18580e8ec1876
  | 6, 17 => 0x288c0a3c0e9c432824b2c15e2306078a20557074742206064300c060313a400c15cbc00
  | 6, 18 => 0x2a0743a092e0002c200c06464b24b86430b150060303b060785c51208753e193b8643061
  | 6, 19 => 0x606128372c1d466214c2d04e200c874441923800320c2883000490000104a7288a96618
  | 6, 20 => 0x3f0e0b4180a0f174b94c8642a22290d4760c1503052b813a1c001e19ad56e19002d83ab5
  | 6, 21 => 0x6138dca7108ccb60c198e0521911830c4160c8557832062ec54a6128f0ec530b050346b
  | 6, 22 => 0x9c000b15f9c89c760c1cc640c399d45417361057c18338b866950b0650487411017a47
  | 6, 23 => 0xb0bc541d0789188296183032162eb08bc0c29304709f0c05c8e0c0c86018c0178154239
  | 6, 24 => 0x6393c46004385d8e05240658c252f83cc61d19a50824128a4866180028018c5338c92c97
  | 6, 25 => 0x359242a5c4a9b92e5b609cc403b65874300c530746aca4d8a84e2e0617c00aa4381592c8
  | 6, 26 => 0x6050000c0c074c2ad158cd541828b300a0c35860702f372e4c23b1f0953218108843a0c
  | 6, 27 => 0x6050dc5b150597ed1248019e1668248180c0cb3cce7f00244322a670a59a230e80030bf
  | 6, 28 => 0x21c18d3010144e880e830a6384a0a030515c92430530603000150b3144ed20c99c2ab9
  | 6, 29 => 0x30a14820c0aa9c7e0c0c35018180003116d0060ed2c1d18a097218061f8b01815030fcad
  | 6, 30 => 0x3f04cce6e6ca546acd0e860c4256608440d81e03032693f064000c0635c003e6b0f5aa73
  | 6, 31 => 0x6da81b41412a111a28382a80033208a0a20056858282a0e0545c2937320ce8b12168d61d
  | 6, 32 => 0x1523466cd1db742a0c1089c80476e235460500100cea306094a4c5000e4300c338300018
  | 6, 33 => 0x380304018238ac3018060504a14
  | 7, 0 => 0xcb8cde670f06542401c881c4ad0eb85c0400637c00de0e9008018560e43c600c800d21e
  | 7, 1 => 0xc8004abc0e89442000b249d800543a4b4eb3207432180c195d4e97439dcc1972b7830e4
  | 7, 2 => 0x782b844195610070000c031c87d77bbddc181380030e176865d60015864000c0037c661d
  | 7, 3 => 0x26860ec87768644400712484239000cdeaf4110e4000050299ca1e112483af3790b9e219
  | 7, 4 => 0x3e5f0a70cb7830927b860d600000744e270cbac3a0c7b3a04e94370741819743b8801d
  | 7, 5 => 0x589002a1d7bb98329b00255bc150f24882bc002f064fb158c43040713e8180c698fdbcae
  | 7, 6 => 0x808a4010077078321d4e86466e0460543aff733f85eef7e865dee974051e61d493f0d618
  | 7, 7 => 0x142720843173fd2e47003ac4ef30ec0c54f70c800b0e80c16d9aa62f80204970c3b430ef
  | 7, 8 => 0x3a000f740c1c32de1124800b473391e6ed00390002f734183c2b0a145ceed0c8ac0105
  | 7, 9 => 0x85a6c310a33af212ad0009d243b843c4bc9278a7c18920e86432198003032000c3992419
  | 7, 10 => 0x6f8a4581e268645600003a4320c1e4004e0c768ac301d0606400de11bcc3b0c0eb903ade
  | 7, 11 => 0x17249cc337e99dd22b490645ce5203b5fb09160646d08313881800153b86640111820c00
  | 7, 12 => 0x49050461919b95ca1e1cc00320c0606418720ec2e144f86bb89ce6179c030e62fc2dcc5f
  | 7, 13 => 0xea90325a0e901cef10eb988017880643cf387864d2ed00165cc198707432580c06c30da
  | 7, 14 => 0x80054305f888305c407031030f92f864301d748743a150029c671076b78de15493f48e4d
  | 7, 15 => 0x71000461d15b8032e1823b42aed768e5be192b97c00fc00060ec340c80018513639c3a24
  | 7, 16 => 0x1d3a000180c3a1bc1989b9de71211001a6f917074d50019875ce1927390be00768ec8000
  | 7, 17 => 0x3106432395e001d63817865e6430cc5e16184a86418321c000591611874191527248d714
  | 7, 18 => 0x759b01819001003a180c3a0324c000003304159d870140cbb5b22b0037994f78c00000f9
  | 7, 19 => 0x760ced0606214408810001041c800be2b0c2e5beb61d3b5c0184a0556800730741847
  | 7, 20 => 0xe9ba202e75864181800074e0df06066005f708e42c404a39a20510c00232eb001000019
  | 7, 21 => 0x9c00147888d22231c861c2b91c38433102f8cdfa000c22046928d21c726174075f000
  | 7, 22 => 0x80c2190006444922885628190c8620c690043ca2187706018e87e061f8920c0603a00
  | 7, 23 => 0xcbfc72000c3cc3a2511c6dfe5f5f864322b0c8a20c180029856f81614430150e801dc0c
  | 7, 24 => 0x832483219419003a186139800920ec1924194936c00230c100330f19c445f1c73138dc9d
  | 7, 25 => 0xc8d03019158763ae6000cda6000a80000000c8749c2382065fe381234031141cbce2223
  | 7, 26 => 0x694823eed738ac00ed0e801d2511797c30000c801f2490c3a524183c80032a51cc783000
  | 7, 27 => 0xac00180c875bc39063a1c0b48380082bc6f0024400201ba0a870a986420014000561d
  | 7, 28 => 0x490743abc842a430e71190cfc000606525140c414001d002b5003806249b275772802ae6
  | 7, 29 => 0x53002143392065d2820cc2a0e390008dc0390e89dcd081d97cb7230c8747600288007658
  | 7, 30 => 0xcb7a4a384e0e4000c788ac005f0c0a83a190000030c00c445c21d10a4972927ebf452fd
  | 7, 31 => 0x3e53e181c98428180c864320c563b48000060664f2679b44b0de0c0cd9c004b9504600
  | 7, 32 => 0x159683a4013b783a17880b9daed30248181d94bb5781d6f161240c273b5d018154a0c4f9
  | 7, 33 => 0xc074321d1e148321d748640110740cc66180cca832050c830801915b99c8000eab83018
  | 7, 34 => 0x8503214bc0b0016a0077af1c87e0c874192b000617f070bc3e224000030aeeb19860322e
  | 7, 35 => 0xc8652418493b8321e88c11d016118748018218643a0010a782d0f00451a800000300092
  | 7, 36 => 0xcb9de4df7fc184f306b3788310002b430150c101ee336c9b03027383ea5e5a6f4ba5b2c
  | 7, 37 => 0x73001dade7413818e60603000ff50050521e2a0e5bc197e865bc920ebb46618000e44ee4
  | 7, 38 => 0x9a17a66151587432f32a064cf32458cc30184aba1c0000005870e819445ff31732f0fc40
  | 7, 39 => 0x23801d2187303000511cc5032ff87c19be196f00080e4001d95e331ccd42910000608040
  | 7, 40 => 0x18004900018fd493c466190c865d01d4900056191c80074008887a6c330c075f227
  | 7, 41 => 0xc85880e03725030180c1003000198743a3b78830323388be000390c8643a1d003785670
  | 7, 42 => 0x65f8334387430e4768303219063205f374e0743a390006400fc000cc801d6f0656436
  | 7, 43 => 0xf1ddda19063dc9ce77e8603200740b1ce000a9f001080609c00520c864dc184b8743200
  | 7, 44 => 0x2b80030ff530bc66682039032181186080000cbcc00199c3bc32ed19c20301e6045032fa
  | 7, 45 => 0x58573b003cdfe180c8603a391c0cd244063ab6742b000643018123bd2400003843139
  | 7, 46 => 0x9e3b4801920065d6e91e074f0400e80072400c8611a82490b20d000c8302c192006018f7
  | 7, 47 => 0x2006524f70c101ee1813b9072730c9008018888005732798027aed0eb4c321574a38006e
  | 7, 48 => 0x203a210b978af1bced34865d0a22b800302b8a0ac72eb0e90000eb0c08524180a4517800
  | 7, 49 => 0xcba1da9227079b8de14ba018921793800250c3a0602b0a8b001140c861f84188b792219
  | 7, 50 => 0x7e3fc3a192306442190642a0c193c24924194c8027c0030c1924776341c541874391e418
  | 7, 51 => 0x203e0822d76c4456157f8020800491003a2b2f3dcc0f11c4504492203997a00003b4ce9f
  | 7, 52 => 0x8387838002e9383a1d0c86030160a875c8ee0a33c66195f9003c9f0e8e42e1872101c81d
  | 7, 53 => 0x2f001241915c48cc9243a4940e623ba217041587400401041c32187c8027f070eba5d22b
  | 7, 54 => 0x34860002ba0a0844400606401400e8e480ed878e000e443865d01811065cc00848743227
  | 7, 55 => 0x888ad3892003ddda166f0004a15161f8322385249dae95306400201c90030de79a483a00
  | 7, 56 => 0x888cc563388bb4309f0eba0a224768e5bc9c890e432ed002483343a10add0ed2000056f9
  | 7, 57 => 0x881008018170cdde33313a1da92a2001a64083000300c1cc503a3c88bc8301e1c0c830ed
  | 7, 58 => 0xebdc303519864721911064dc2e828003a9221874721976865bc2e23860306d0b0640000
  | 7, 59 => 0xeb85da408801418007d391e6190e968001847801de1d723f0301d70bcc720ca2a9c3a27
  | 7, 60 => 0x4a80064e07241d245f1b3fc782b172b43a5f311008107140e476f3a33dc309215900002a
  | 7, 61 => 0x64242c18768643a0c490648e18490ac182b3b248321d00248302b768607261490743106
  | 7, 62 => 0x8621c3a0c13c25d040608f124180ca49240073379281d76d1c32000024a0e21491002800
  | 7, 63 => 0x17b7800a600145ff4880064be00a190224c50a3dc2d0788b7a169241101fa000e8602b09
  | 7, 64 => 0x1ca49042e119f880007f874001d0c0005ef72006214ed1c945bc27203b43a925a0e18023
  | 7, 65 => 0x398660037444302b852483000722d220de7f8e4000c0f08c00e95f8743019150647218
  | 7, 66 => 0x158605425888004ee414bde083c7408056920c4401800495242c920bbbc33100c3b5b2e5
  | 7, 67 => 0xe8e4803953b91c82ca50ac669215a482e39200303a2c8310222180c10030f31241872f3
  | 7, 68 => 0x7fc29250953c2a22d92006080320614a24330610400e81cb7920f70eafc560c0e8503a18
  | 7, 69 => 0xa801110c0e4fc2b0c3cc801d0b860c4180ec513447
  | 8, 0 => 0x64001873379c4400c06030ee0e862129274c40721d00075c0190e86430190c800321d
  | 8, 1 => 0x800cde5060c06000330c3dde311740643a198a43df0180c0e5cc180c861d619770761510
  | 8, 2 => 0x7cbb432e9733cc30180038400df6f3960aef84402161d0c0020eff000603a185e3b40019
  | 8, 3 => 0x203b431140e8cd24de0c3b5781d0c860330a0c8ac0019000643019838603a2b003843a92
  | 8, 4 => 0xc060001d0c0003a18000b0301d0e87620007fbe43ade8206030f2860ac32e40c87400fc
  | 8, 5 => 0xc8001800700ac3b090c389f81d88061dcf30c0e456fd0c860301d6f860181873861de00
  | 8, 6 => 0x39c33098442800197e07430198887430180c43c00180c8e5dcf700074301d0ea483219
  | 8, 7 => 0x6f3ac001d0006000e672a4880000c8003a188541819080c0620e0072bb4302c0e8760818
  | 8, 8 => 0x1e4fc0c102131188b9066398a0660c1d70bf5be180c0643a0c0c3b43ae80c0603233
  | 8, 9 => 0x76860001900061ce18158ac81080e87430f3003e5d110748603aff7886032fd6f391f039
  | 8, 10 => 0x83bac321d8306030400e800321d0ccc924180e87430eb7707430400cb9dc4000c0001800
  | 8, 11 => 0x83b8818f97487430398887466390c861f2e9490760c19060603a920cc31ee007440030e0
  | 8, 12 => 0x76874301d72874662c7387432000c0603019003b433100e801ee1884074661876c24321d
  | 8, 13 => 0x1c860320c15c1800180c24a14e87039c3aff0037880e48a24832002038031140c8606618
  | 8, 14 => 0x723dc3a400c41c3a1d0c06124180e8e456e10c0603a1d79901a6eb00074001d0cc30002b
  | 8, 15 => 0x60300c720b03a180e87480000e8606692
  | 9, 0 => 0x1d0c074301d0c0743018
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 5 => checkCutEntry dom_60 roots_60 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 117 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 117 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1292 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 1280 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1292 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280)))))))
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
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2015 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 2000 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2015 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608))) (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)))) (range_split (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992)))))) (range_split (range_split (range_split (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 z7_1104))) (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232)))) (range_split (range_split (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296)) (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360))) (range_split (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488))))) (range_split (range_split (range_split (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)) (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 z7_1616))) (range_split (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 z7_1680)) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)))) (range_split (range_split (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 z7_1808)) (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872))) (range_split (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 z7_1936)) (range_split (range_split z7_1952 z7_1968) (range_split z7_1984 z7_2000)))))))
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
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 453 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 453 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 25 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 25 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18446459081029320704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_112421__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_112421__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340193751567929723214132215755621531648 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340277109733903363304212929983388581888 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18446459081029320704 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_112421__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_112421__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 10
    ⟨fun i => (34 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (19 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_112421__k12_aux
theorem PEqualNP.Outside.V_meta_112421__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340193751567929723214132215755621531648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340193751567929723214132215755621531648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_112421__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_112421__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
