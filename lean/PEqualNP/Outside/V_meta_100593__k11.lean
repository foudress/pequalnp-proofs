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

namespace PEqualNP.Outside.V_meta_100593__k11_aux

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

end PEqualNP.Outside.V_meta_100593__k11_aux

namespace PEqualNP.Outside.V_meta_100593__k11_aux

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

end PEqualNP.Outside.V_meta_100593__k11_aux

namespace PEqualNP.Outside.V_meta_100593__k11_aux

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

end PEqualNP.Outside.V_meta_100593__k11_aux

namespace PEqualNP.Outside.V_meta_100593__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_100593__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_100593__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_100593__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_100593__k11_aux.BaseMask_aux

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
def goal_61 : Nat := 0xffa0f0a0a0000000ffa0f0a0a0000000ffa0f0a0a0000000ffa0f0a0a0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffecf0a0a0000000ffecf0a0a0000000ffecf0a0a0000000ffecf0a0a0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_61
def pairsG : List (Nat × Nat) := [(5, 37), (12, 44), (13, 29), (13, 45), (21, 29), (21, 53), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (33, 37), (36, 37), (36, 44), (40, 44), (40, 56), (41, 45), (41, 57), (48, 56), (49, 53), (49, 57), (52, 53), (52, 60)]
def r1sG : List Nat := [5, 12, 13, 13, 21, 21, 24, 25, 25, 28, 28, 33, 36, 36, 40, 40, 41, 41, 48, 49, 49, 52, 52]
def r2sG : List Nat := [37, 44, 29, 45, 29, 53, 56, 29, 57, 29, 60, 37, 37, 44, 44, 56, 45, 57, 56, 53, 57, 53, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [57230910893093]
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
  | 0, 0 => 0x7ff800f80fe00f1f3b01b1f9b09bd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffd6bfd0fe95f9f7b4bf5fbb1bbd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
def pairsG : List (Nat × Nat) := [(5, 37), (7, 39), (12, 44), (13, 29), (13, 45), (14, 46), (15, 31), (15, 47), (18, 50), (19, 51), (21, 29), (21, 53), (22, 54), (23, 31), (23, 55), (24, 56), (25, 29), (25, 57), (26, 58), (27, 31), (27, 59), (28, 29), (28, 60), (30, 31), (30, 62), (33, 37), (34, 50), (35, 39), (35, 51), (36, 37), (36, 44), (38, 39), (38, 46), (38, 54), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (48, 50), (48, 56), (49, 51), (49, 53), (49, 57), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [5, 7, 12, 13, 13, 14, 15, 15, 18, 19, 21, 21, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 30, 30, 33, 34, 35, 35, 36, 36, 38, 38, 38, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 49, 52, 52, 52]
def r2sG : List Nat := [37, 39, 44, 29, 45, 46, 31, 47, 50, 51, 29, 53, 54, 31, 55, 56, 29, 57, 58, 31, 59, 29, 60, 31, 62, 37, 50, 39, 51, 37, 44, 39, 46, 54, 44, 56, 45, 57, 46, 58, 47, 59, 50, 56, 51, 53, 57, 53, 54, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [41880731331621, 47395217681464, 33050414163229, 53983831863864, 57351524066604, 45136266342949, 41846254150956, 29751963560989, 57230944580133, 47378038463794, 33084773508381, 29786423960861, 54061394439224, 47408303911468, 47378240576805, 41945375322661, 25353832770589, 57230910893093, 33101953377565, 33084857394461, 53966719105573, 33085008389405, 27544349258269, 41966950819116, 47343880838437, 38582147947813]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 39
  | 5 => 330
  | 6 => 1406
  | 7 => 865
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x39611871
  | 4, 0 => 0xf60a8f4fe6063cc4d6ae9836cc080442c034fbf2bd40322cbb1c535ab0032929afdeb888afc0aa1bac93c000a17ee607a01f7f209efb06bd976d25fc95f245ed95822ae98a4570798965414777c7d159732a946b6fe4d60b6d5a869b6cb7cbe1694fb8a76183c6405db638fe4f8edce24a031abe47af4aa43ead750f3afd7446337f85892e2b25c828d717c02372a77d2277631d1b69b6760c910752
  | 5, 0 => 0x2e36ae522b4a0d5928deb81c28cbc94628996eaf28298c5f276bede826f362a12678c4562606c0d824d3bdbe2419ca2023fb916f2393bfa622850d932167f841202faaaa202215df1e41097d1d4d10ce1cc6296e1a077bf219af1b53194a97ff19351a881904f0271875b7a81663cb7c161a2ae2157eec501537d0b11513de35144412d414241e1b13e7b2e112376c3d11c9786e118fb78d0f561ed50ebd1f460e7eacd20e7a38bd0d4762a50d213aee0ce2912d0ca3b5de0c7cb5840b57b0b00adef21109e23af308b3fa71089e75c207f9ed6106f786ca06a3dd3706a169930546aba40517bc26033c24b902e354b502c31dfc028d2b8802131cb500b767c7
  | 5, 1 => 0x6183c640615cd9b460ed729d5fb2627c5f9dcd7b5e21adf85d8c46e45c97d3585c70e6e259df37c556ed9205563107e255cc00b35564a44354d27450535bf0745357b00e531087ab527cfa72521bb06851579800507ae9b64fadc8374f839dab4ef6cfea4e8ca77b4cc98f984c51e1ab4ba9d3944b5769d74b44d3064914686048fd3c854804592247694dc145887d33457a83134418903743b4083643382105403aba553f83dc9e3ef04f653e50baa03cf59fa73cb0cf763c9aeec43bd339743bb58b163a517aea37bb061237b526f4377c4b01357788fa347411ee32dec13332bda591329abcad3253a929324df6563161dd0f2f8185262f70ce972f142def
  | 5, 2 => 0x96e4739295594c6a948480a3935608459343a685931dacb1922d3fdc9105f95290bc308a905bf875903d7fc38f4176b68f362ef28ed24b088e8e32468dd1eeb18d7353d58bd4ae298bbdf9c08b23e0178973758388c30804887cfa09874aa46184eb354f83af27fd808380b17d4f84c87d3b0b677ac1ee397a5b957079d41f66793eb5f377bd0070773e9ee576f460f7762c52bc762410f975797d74749e2bc374324a9773a9686f734f6e0173235df571df150e714d45e7714ba1696fda28d76dfda1fb6d74c6496d2391ec6cf05c106b581a336a0153b2690fbe5b68948e766607e9a2658fcb7864388f0f637fe9cf6363ade0634142b76335888a620fd13e
  | 5, 3 => 0xbecd1b04be469baebc3d7c96bb73f305bb31650dbabd0e00ba5f5006ba346190b8392eb6b70b9a4bb5da81c9b5d21a6eb5a82bdcb51f69c7b434601db403fbaab3359932b2febf6eb2fde186b2837e66b26b3235b10be24eb04ebfa5b019babeb00897cbaf862d85af65eff4af4200cbae8ae2b2ade580afadcb7fd2ad6be8bdad1be533ab23472daafb3adaaaf0ba4ea979e645a7fed1d9a6faf3daa5dfe605a58aeb3fa35383b1a301475ba2ff1743a2b5f7efa2653de8a0f74213a038df549e8c9e819e2b2ba29d8766ab9ce4dc349c4fb3119b4c3c059b1007c599bd0b2a99455864988011799856a4da981affab9802659697640f41975225f297318d62
  | 5, 4 => 0xf52fddf7f4021333f3e0ac80f1bc4a44efecc02fedc69f99eda7d34aec385d94eba4d05bea5907deea1a8b3dea1241fce6fc462fe5c6bf4ce56c260fe2a7b7abe22d262ae18c318ae0bc32afe02c2b8cde6f5cadde137640dc33b178db631905d9f129c1d97323ebd909d060d8c44284d6a33cbad64da602d5adbbc6d50376a2d4ce6d2fd461583bd418ed4ad03a034ecfd9e05bcfce06cace8bf389ce8bbc3ccdf0e396cd0dd7e0cc760387cba49ca0cb669426cb2cfe03ca518c88ca1f7d04c9fb71b4c9ebb417c9a64365c98cbca7c915c72ec8367ebac7cf6b27c7c765fec7a1fcfec68a8c93c441012ac40612dec375d453c2f2f18fc214e392c070157d
  | 5, 5 => 0xff4464bdfe99ebb6fc3dead4fbcdcfd0fbc8a7a1fa210620f9a8af1cf958e624f8556f18f5dbd998
  | 6, 0 => 0x93f541f0923a497090ca4c609019cd608f4d4d408eb11d1088b9c3708461754083052a9080a58d507fe25ca07f819730784074c071ebcc6070b6e2706e534f106de02a206d9735906b6b95906a21a9606a16993069930c0068b2e440684843b067c58150676a099063e36ac061ec7a905eabb9705810d2f0573298d0567fa510524aa2c04e437fd0476d0890434951c03fe10b503ce392c03cdc48a03c64a0c03b0973303ac249f039208d6035dc2d903016c4b02e2debe02d338cd02be9ad502ba592d023fab940207ae4701e875c1018fecda0115eb390105986200f97fa300ea61a600aaa5e400a4af8e0077456800714b73005cc4350045c7620010041b
  | 6, 1 => 0x165cf8641654102916432b46157f2c9b1555492d154ed0c31541059615258b781517a7d614d687991487069a146dd678141724b9140f1f9013b13c8e139cc7c713678a1a134044b81317d7c612e6d71512b7be2112863df5122e34fb11b98cfd1182c6e9116a643911154bd010ef39b010ee9665108dfb00105b092c104494740ff03ee00fc58b2c0fa92abb0f47b66e0f3e595e0f39231c0f1a01910e49ffdb0dee402b0db0d3410da2053a0d4698c10d403b2c0ce919930ca4f57c0c90f5580c76b2fc0c5be1980bc473aa0b8dbacc0b8161930b1419d90ae213d90a98adaa0a82b9610a5a9dcf09edd5850996049b097f4255096402b7094cec420947cc9f
  | 6, 2 => 0x21e938f621e14bf521dc168d21d6d25821a14174218bc208217ea9052127453220eaf1c520d22ea620a75a512014b8841fe205301f601c511f511eb71f4a28031e84d39d1e586d1a1e44f6091dfc4fb01dca00fa1d815c911d69ae611d030f481cb356241ca61ea31c7cb5f41c70d18a1c4478291bdc203c1bd1cc271bcba7ce1bcb53811bbefd001b6b0eae1b59c8011b086a1c1ae554351a81704b1a498a2119f58fc019b9c86819af0e9619705f18195757621923c09e1904f02718e348b818c510ff18917f9418778ab4185ae160184b91ca1802eef7180213c217d0e5d917b1544817a2a4131783d36c1780280517744cf81768ed6f175787351746a36f
  | 6, 3 => 0x2bac739c2b9695c72b7594362b6cc0692b360b8e2aff67d92aef28452ae868082ae33e892acddf862abba3112aa184d62a1cd3222a0c15eb29c122cf29676491294cfc6729489d9e29475b4129450b2728e9a92228b9c5e428996eaf287282232856342427e1f9eb27bf8f0327bf349027bc39d027b860b627ab8edf2791efa12749ceb726ebfa1426aab89b268e25d42678c4562675e9362620b92626135ace2608ac4425f88e7225eb7b9e25999f73256186ad254e456e2492409523ca24ee23c6143323b5113223a42b1a2393bfa623868f512380ca8523778ed623337b89232062ec22fbe34522e4e37422b82bf6228dce74224d0eb52208915721f40ce0
  | 6, 4 => 0x35ae06d035ab7128358231293543abb53540167d35389f9734eea3f034bd92e334aec5c53459aef934173658340c055d33c91f5733bf6f8233b541fc33b0f4e33385f826337044fd33489dc6333c765833390d30331278fa32dcb7c432c1a86e32a284ca3231cd20322057b631cf1e5b31be3162318cca7d310afcac30c2e3c530bf5dbd30b17a1b309d316f308b8d4b305bb512303758fe3022c3092fa1f3752f89bd162f8185262f5852db2f5733242eef713d2ee471112eb1aa0b2e9f17e82e8223a12e80e4e22e6800422e3e0f752e346ced2df8a9bb2d7eac952d25dada2cfd4cb22cce2c512c25485b2c03c04f2bc998c72bb595f62bb0a3602baf016a
  | 6, 5 => 0x3fa021c53f5575473f4d701e3f313b653f11611b3eded28a3ed8603b3ebf5c103ea34f7a3e53be0a3e51fe3b3e12c7723da2639c3d7b1e3a3d39b9683d3209773d232ade3cc869d63cc5e1b93cc117773ca896f23c6ac8df3c5d338d3c5919dd3c2d8a3e3bec57983bda3af93bd5ac933bcc4b8e3bc9a6543b8623143b4c225a3b1db9713ad7d8023a8d85f33a48ea8e39d4ef2839d2a2ef395f96ae393f15b638cc097538a997b9382e8b053827a0bb381475cb37fd374c37bb06123783e8a1377f317637698972371fff31371992e836e7a06836e6415536db4df636948cac3685a8353682573d36419409361d32bd3619abb13604516735e23bea35bd9f70
  | 6, 6 => 0x4bfbcd8a4be9badf4bb7caf64b3d20a54b3060ba4aaf9a9a499b524549875221494d6eaf4909a74348bfad1f488b615c487d7dca47a969a647a44d394798997147692441472212fe46f8474e463ca7d645eb319d45d63c9845cd172e45ae052b45a5e830459be4e145701e224557a4644526af7245125af744e3171544bb0194448e9c83448677754479c3844421a80f43cfd02243bdc42543b78a8843b4083643a5743a433fa33f42ed00d242a7b765428dfa8a4241471a41d7788e41d63d9941c446984197cdb1419260b74183cd8d41817bd4417c5d42417ae7e74162afab41135bbe40d19f5740af9070407c2034403786d240318a9a401198aa3fbe6cdd
  | 6, 7 => 0x5ab36b705a7232805a545ee25a2dc1cb5a2cc3f45a22c19f59da0b62592a4abf58c2049758bcfd23589b9a1a5896ffd4587ee9ca582e775e5824f76e58048aff57c88997578794ff5785626656e5f14b56d50a2756ca67325629f485557784d6556c449f5536eee05511616d54b718e253ddd8b0538a35da535c08d152b7de0e52b0740e529e8228522c2f29520d5c24518ce16f50fcb6f250f2431750891df2506d52fe5069a20a505de6e35055928a5039de7b4fce55994fc1be7a4f9ecc0d4f82cb864f5a6fd74f0c24e24ed4e51a4ecd1a174ec6e29e4de48f124d8440ef4d4c66a74d4406294d0678c84ce69ba94cad02654c7d48184c4635e04c126433
  | 6, 8 => 0x68cec90868a775fa68a75330689eda766821124f6785dc5d6740f297673f7ebd6724a555670fc654659009a4658fcb786539ae4665033ab064ef0a7e64c53b4c644c16fc63e8e7d063bcee4263b20ec36383c8326365f149631f464862ef45bf62d8cb5d62b810eb628562b16257e376622d70af61b265a16175c9e8611c9e3a61113cc260c081b760956ca7602cf47e5fc3552a5fb2627c5fae7b465f16df6a5efeee205ef79c135ec6a52c5e5c21de5e336db75dd275755dcecf725dc250ec5d8c46e45d0634165cfc81f05cd1fa5f5c7648fe5c70547a5c59c8585c2df5455bebd32c5be06a935bc465f75ba4f13f5b45a6f85b10ffe25ae9e52e5ac1f24f
  | 6, 9 => 0x7603a2dd75d4a242758c4baf755c77a175580d3b754b623c7508c42d748fdc0a74867f45747a456a74391d8f73cb3afb736c3eab7344af81733b1c33732e361473241c6272d87a347260638c724a28ca7244ecfb723ff34271faf6d871deedd171c71b6c71a0c8457183ab2f715db15b715da114715349d8714b609870f57a3e70a27f4c703bd3726ff36b346ff228d76fe5d5ef6fcecbca6f0c3ede6ef5db166eefbaa06ed9c95b6e949cb06e109c496de80b696dcb66586d96c7aa6d89a1566d19a2926ce509516c76c0d66c5e9d666c195fe56c11f35b6ba3b7796b824d4a6aca05646a88c30f6a74f2846a5a9aa16a4ef8b069fdfe6a69db693d6962f98c
  | 6, 10 => 0x82f3bceb82cc14a7829ec2148285088f82771924825b8c1e8208b7c0819b4b088168451380f5fc9980db865f80ad4d1480a2987a804efc0c8041186a7fdfd4d37f9e142e7f80bf6f7f5b88137f488fe57f0a86f57eed42a27ec15c8f7e8081947e78e3fe7e6b005c7e2eb6377e09b8877d9e80da7d76b7087caf70637c6b304c7c5a51ca7bb3936c7b5f831c7b59935b7b4534457b35a4047acc2fde7ac1ee397a98c0657a6fc3027a666c3c7a2be2bb7a2269da7a1335a87a05332c79e743ee79a44cd9798360047976ef16796125a87910bfa078b944807834c39577bb5590779a8f9a776db15b776a2b53772d50a8767b9863764d3db5762b9969760633f3
  | 6, 11 => 0x8d7f7abb8d7584e38d6263cc8d10b7248cd3a2d48ccae75c8c851cd58c848aed8c6185ee8c5265bf8c50b5c68c0b847c8bbd288d8b7197cc8b5be9dd8b5077a08b34a47b8ac8737d8ab2318f8a7a9db88a34afee8a0a54278a008a5989d75f6489c7895789a3748f89694858894f828e89460f6288e2a85688d6051288d089a888b703e68899f4ab883d2e4d882c496a873bc9f4871e0737871a86e486eeafff867b4f918619a83b860042dd85f83db485bc2eb1859c5ef3859b2116857bf6278577d885857534288534d07984fccbd184c9baf48498e7e784689b4d844d313284075be383f14b3383a9cb6a8387d6b4836fb0fb8341e6cc834093328311ce55
  | 6, 12 => 0x99179fc898dd0cfe98999b3d985f075a984f4b6e98075cab97680ef196d481b8967933609666623b965fcdcc96250d3795e9fdcf95cbfc5595c7139d95bdb7e295bc737e9582b19295225003951c56ce951b02e394eb822c94e7b02b94a14a1a94825339943d66309419aea493a3f677936d2990935f6e71934f2dc4933339f8931980a792f9ae42920a19959200120191d7069f91c3067b91b2d592919631ea9180cfe591674873913fc9519121ff0691111a2390fb28699003d8178fa573e08f6a7ab58f648a5d8f4be6f88f468a9e8f2a5d038f176e2d8eeda6768ee513968edd0e6d8eb7a56d8e8f081c8e4e62f08e26e5f78e21c6ac8e150a0a8d807e69
  | 6, 13 => 0xa655fa48a5cc4276a59a5c9ea5090606a4e8a56fa45d7abba4374f60a406231da3e292d5a3c7f93da3aa8a42a3a74f86a37295e4a3235a76a2e693aba2dae39ea2b19d7ca298a4bda22e2077a2033cf7a2012ffda1fee3aaa1bb9815a190e44aa172db3aa143d813a11d0016a0fdb8f1a0c6eeada09d1fd1a01e7b809fe530d99f67cab99f4d72d69f439daf9ed629319ea6c2f29e796cc19e7204bf9e62a20d9e2dbe589dfea5d09dccd3d09dcb64409d861ad39d1ecbc39c39de959c33cacc9c224ca49c18e74f9c029e899ba41e079b6f6d719b6995939b5bb1f19b57be799b52b2589b3c76da9b1a9d6d9a28e1929a20dc6999b81381995be1e199428cac
  | 6, 14 => 0xaf9698f9af81c9c5af4f6175af3e270eaf0db67aaec62742ae7a07f8ae6c4ac7ae341a2eadcb7fd2ad81abe0ad818e10ad5eb34bad4ca7d7aceef7fdacd99b96aca39ab9ac98b506ac8c203fac81ce7eac671d8fac3c988dac2bb3aaabe61769ab94a992ab8e7ab3ab6e7098ab6b67d5ab528a30ab4f9e0fab1dd4f7aade6832aab60831aa9b79a9aa9397d0aa939139aa57abf3aa4ba25eaa4adaf9a9ffad1da9f7a7f4a9cb115ca9bd601aa9bb98f1a902b10ca8fc3611a8ca7341a87daad0a84c9b72a840ecfda836e608a82bb8c1a826a19ea8255610a8251c4ca7c8618fa7c38a13a76b4f4da750f76aa73aa27aa70aed3fa6ea49e5a6d7c214a6768364
  | 6, 15 => 0xb9653685b963f4b8b95247afb91fed18b8b8baf5b8a2345fb8a0b45ab878f4a0b867554fb84f911cb83b910eb80fdac9b7beecdcb763de43b703ac90b6eb9488b652d908b6187b80b601d15fb5cf4292b5a0a8acb57ec089b54b0e2ab541d441b53b688ab533f09fb469308db45c7ddcb40a363cb404d9d9b3ac866ab3a5e05db371f52cb369e4f5b353406fb334208fb2fde186b2a00218b2454cc9b23f27e3b2295fe2b2003480b1e781c5b1c9a275b1a7c4f6b194ccd3b173c85db1627b89b13c9edfb0fcb694b0b62913b0af902bb0a2373ab0512c3ab0502006b03b1c5fb03a9b5bb0380c7ab02a2632b0229b8bafedb434afecda51afd73875afbc92cd
  | 6, 16 => 0xc4d7f9a1c463bb14c41f7a59c409e3b9c406c3f6c3fc8378c3ef848ac3d7ebcbc3cfe6a2c3cecc72c3b8384fc393d79fc390b2f0c34137aac3248b03c2e3783fc2d474bfc2aec2d5c2689bffc1fd94bec1f001dbc1e98dd2c1e3ccc1c1c0d374c19cda02c18412e0c1438dfbc0c5fa01c0c020cbc0be033ec0b000c2c050b0ecc0321d9bc0190e3abff74d00bfc27170bfb9dd08bf2ee437bef2acc6bebfaa2fbebd2cbbbe857965be4c084cbdaa85b5bd263ec9bd015709bcf80b4bbcb5f9c4bcb1cb9cbcaf6157bca3e7fabc5e719abc17a59abc065f25bbf07120bb61a7a0bb37a523bb1e1937baa52b5cbaa417eaba839583ba760891b9a7955bb9720104
  | 6, 17 => 0xce766a17ce0776eccdf2ef4bcdaeeba2cd84ce96cd56adafcd4223a3cd021b4ccc7d1510cc7b00e8cc3c097fcbdb705fcbd36b36cb975c33cb1fb958cb1c5589cb1a2b04cb03cefacad7f953cab8acd7ca89ae5eca446c1aca285eb4ca011952c9bf2074c9a2d3f7c994d17bc98ce79ec96d8c19c946bfc4c8e35df6c8dd3f94c8d25efbc8bad58ec8b38556c8a417edc89d7b8fc88028c4c85246a6c83f717cc8357b33c81312a9c80c58dcc802f5cdc7d9c888c7cf6b27c79d9448c794af50c75cace6c7581aaac7230208c7085c8cc6fa342cc6e378b6c68a8c93c660c4d6c6456ce1c614d73bc60b0f82c603f258c5f6023ac572457ac51c6a56c5159308
  | 6, 18 => 0xe054a0c7e0431105e01fc44ddfd42396dfbcf95bdf96b229df4a8428def4a904deb0384fde50c2b5de3a34dcdd71a4dadd580b4fdd0a9b62dcb029fddc90cb08db01361bdae9d0aadae8ae8eda8c7f0bda7c779cd9c33733d96efa81d90b1697d909d060d8df20ddd8cca263d854acfdd8433787d78489b0d77e46d1d732ea92d72a032cd6d828a2d636b048d5c3afe4d5bb2f15d58fe12cd5881eb6d5729a07d4b21afed44946e2d43a869fd42b4bffd4283aa2d3f8399cd33c00f7d2b65212d278f308d23889ebd2303464d222218ed198560fd1847f7cd1793065d15b7c90d0f7e362d0654eead02c02fdd00fdd70d000bef7cf9308eccf5b6342cf104267
  | 6, 19 => 0xeb5aa787eb2ecc85eac3e854eab968cfea90c059ea777e3ee9f74c6fe9bd95f2e9827d08e95e0499e93527ebe92b2b22e8eeefcfe8ce8d80e85bc3b8e83449b9e807bb1ee7f44a52e7e42d54e7d82b47e7cd14dfe7bd32ace74e08bce7455319e6f82d98e6da59fae6b3bce3e68f2b45e664a05fe65553bee6527f1ce5ee6b45e5d3fff0e5933245e5877c0ee558f2b9e556b1ece542f83be5243a57e50d3a86e4df89c8e4bd6d7ee4af6b02e458c67ce430e869e3e26edde37a1297e3672bb8e33999ade319d0ffe2de9862e2cae4a0e2ae4011e2a22ed1e253cb3ae1dd0834e1abb9bde17ef874e14b0c80e125a909e112c699e10d9320e1058df7e0a73a57
  | 6, 20 => 0xf63bfaf0f61649e1f6045146f5ff2455f5ece40cf571d971f570f4d8f52542cff4fcbebef4e87bcaf4b1393ef4a3d026f4468a17f421cbc3f41d9398f3f7756df378519af36d449cf353e2dff31a1c8cf3181916f30425ecf2cb26b0f2a9e7a4f27c356df271d091f21f4530f2099ea7f183bd6ff0d596b7f0d41a31f0cfaa24f0aa7ab3f0939f61f075def2f0666687efff8e87efa703a7ef8cabc4ef8bcdfbef484194ef12d323eec41fbbee58d852ee58be30ee12c54dee0d2566ee090b10edf20b3fed95177bed454e83ed1e51c1ecfd23f0ecb2ef96ec7303baec5cb949ec452a34ec41d777ec127ce9ebc3691bebb2e6e3ebacee1deb9e1ad9eb6474ec
  | 6, 21 => 0xffe0ca89ffcabaaeffc21017ff949e93ff7c78a0ff72ec8dff66d6c4ff63888bff4b81f0ff04e745ff0316fafee65ea4fe95ac2cfe842064fe6faf54fe55c591fe035558fdf4a2a0fdc1c2cafdaefc54fd93ab53fd90beb6fd76da79fd6e64c1fd5cace3fd2b3ebafd03f230fc91d61bfc697111fc6939e5fc02cecffbe655c0fbe5dfa4fbada986fb7bd62efb062e18fafde7b7fae848f5fad792e2facfb439fa9321d7fa1b5c1bf9fa5aa8f9963cc4f98f4b6cf97a08f4f9695198f903a508f8521aa4f7aac0bdf78b280ef7751f32f760f6a9f7519e39f707d571f706a827f6e2da10f6b5bc52f6af865bf6ad0987f69a08d6f68924aa
  | 7, 0 => 0x13cb5eb413b478a2131d3b5412cd7365129b112512895f39122bc8a911f546a611c9fc59116979de108cbea2106602d21038dfc10fb8102d0f88aeee0f52f7e70ef521b50ecd7e060eccb7400de1f81f0dbed9ef0db6ae630db3a33c0d359d660c11c00d0bacb27f0b8bbf6b0b8161930b5d6d290b54aaed0ae68dfb0ae213d90a6e47250a5133e10a4a180909d82e5009d73f8709d69a7109c8d28f093db6800890a29b0801277907852a5a07540f0806d9735906d33f7405a02dba058c8cb80544cdf60499b2c1046cf47e0451cc9a0402104d03be3f610396e73d02fbbdeb02f5fddb02c7e1c601dd076b01c0cf2f0122554d00f97fa300f26ece00e84b5e
  | 7, 1 => 0x225227cd2232fccd21f40ce0216e7aa22136416c212bd53220bd10b42029837b200a811b1f601c511eb180c41e586d1a1dbf2e791db36f6a1d9a46a41d0c61251c9e7def1c7f660e1c4478291c1160c61c02e4e51bebd8d51b9b06e31b96e8611b7dd38d1ae554351acafc521ab4d5741a507ec01a28899f19f5b22a19e4b47719b15e681983ef5b196939d2196926bf19570811194d07b418b98c20189246be186b8f5c17c5189417c2485d17b1544817a485a01780280516ed244d169ad4dc169873f5168319a4167ebc1d161ad833161a6e1f15359cfd15303b8814c25be714b7efae147be17a147387c814445611141f8fdd141724b9140ddc3213ec0a33
  | 7, 2 => 0x375c328c35db2393358f846f35895b04358261573578c84e352ef43834d1c21a34bd92e333ac494933513a60333c765832c6a5cf329731d931dfadd331c32ec331b30d7c315f0dca313507a630c2219f30bf5dbd30b17a1b30a941483015b40f2ff00c9c2f1086872ee5f83b2eb1aa0b2e7627092d6782ad2cfda1512ceb381e2cc710002c9d909e2c8c60822bb595f62b5379482b3f852c2ad2a9b42aa95048292e66d928f2496d28a5bcb426ebfa1426c74c0626b609292664b321257200952564f23a2563fe192538d78525029ba324f1d90e24c4815c242a74e0241a19e723f62a9c23ca24ee23bebf2123a42b1a2358f6eb22f2b39022d42c9422b82bf6
  | 7, 3 => 0x48be36e948bd6fe848a30f48480f820f47e5621747c09368479295b9477294e646f3f1d646e757da46d9577146cd9c50463a0f1745d1eda145a5e8304541e848452bb7f645125af744aae8624433319843cfd0224389e25842a809fe424b4c73419260b741817bd4417604ab4167ad0c4125de8a40fd5c89409f8ab4408d4406400015073ff9b6cd3fd89f2f3f5575473f4d701e3f1911403f11611b3ef2c9303eca17bc3e51fe3b3da2639c3d7b1e3a3d4b1aee3d084ce73cc117773c5cd0913c2d8a3e3c0f54cb3c05e1c63be83f2a3bcc4b8e3ba453603b9517d93aefec363a9cdd1a3a43de833a2919be3889bf72386dc675384956683783e8a1376a4f69
  | 7, 4 => 0x5b8b47325b1760205ac80da45ab5abb15a910ab55a7232805a2dc1cb5a24f22f5a0f56b159bf3e13595bb8d458c7da5458bcfd2358871ddb57c4634856713ef9563d6c9d560409b255fdc57d55e7a0d6559741d6555e780a54bb1162538ed0be537f76e65310cae852fb438552b23514527d3daf526f455b52652dd551b439c45164663951529dc450d632f750c1bb7d509f8ca3509cfade50429db5502e2e444f85907a4f2308104f1c75a54e7e3e764e31041e4e26b9014df67c844def43ed4d90f8004d2f3c8a4d2885244cfebf194cd3f7294cae6cf64c8d80f44c50a0f34c1adfbd4c1021324b8b4c2a4b550f714b0d465449d837ae48e4e5c048bfad1f
  | 7, 5 => 0x711403f86f7a8d556f36b6b86f1f7e7a6ef5db166ee55b736d7b8cdc6cb455396c96dad26bf88c416bee9c076afb3f026ad542766a75398c69fc3c1a69da458569904ec96986998d69415288690b0d3968f8c50e68e6a66068c0f37f686021f667e36ec2679e3ab8679b211f6768e191673423ef6722ad0067108e52664a2e4d6640f86d660e5a6c6608c41365be9174655e0be165508c2c64bb1a68644d15206438425e6430b85d63ff7f4763d8096f6257e37662125aeb61d2dd3a61b0ce8d61279f2a60c081b7608a602b603fd012602cf47e6013f4556001d5a75fecffb25faaa4325eec2d245e4f53365e4e7aea5d017f515cfc81f05c31ff3d5bcd8fcd
  | 7, 6 => 0x85a3bc0f859d96c6857f377785203f78851f22be84fccbd184d2c17584689b4d84135e9584013fe783b31a7d83490ab0831991368302b3d6824f20f6824ebd76821d710e8208b7c08201726981684513813e6f728128f3f380b185228077f719804dee4d7f2d59fd7e4db8a97dd7bdf57dc3c7c37db3707d7db0481d7c3a52057b7c8fb07ac3e1087a98c0657a5ac6337a1335a87a05332c79ff8fe979fc07f679e86cae795af53878e4f5a278ba6f2e789d435777cbd182773a3b4c770282c076cf8eee76abcfae76a6ae13767b7133764d3db575a33707745f98b173f1936973ba132f739f2b397278be207260638c71e530e771e3fb2171cfa26f71631f67
  | 7, 7 => 0x97e4107297941ecf975031b796f519d9966e67f09668f5c095feb81b95ed985c95c7139d95bedaca956af0e4955b050b95546bd094ffe11f94ea215094dbd1b494acc95294a14a1a9492ddb2947f4d459437159c941af6919353153f92c42ceb91ffdd0791e23aae91869cbe911bcb6190dec3a290943691902d5b0c900cc7b68ff96af68f8b65ae8f0950aa8ee513968ed4acb68e82677f8d8425078cac4f718c97eb368c8c40a78c6c5e0d8c0b847c8b9a7c8c8b3625d88b33f1af8b1d15ca8ae474e18ac1d3288a89889189cc6f6c895dd9a188c8f860888973eb8863d05b878389bf87263362871dd38d861a5c81860042dd85db428985cf5b4385b3ccb1
  | 7, 8 => 0xa888922ba7de7870a77db8c7a77550a7a6ea9da8a6ea49e5a6bea662a64e8b36a5ef21d7a5dd0329a59a5c9ea55b949ea54975f0a48e9f99a42a80b8a4234630a3dc3944a3bebdf8a3ac4ce7a396f37fa304b735a27129fca1f4e361a0c6aa12a08341eba07a6a93a039bc45a022680c9fd23c049f57d0349f439daf9eadcef39e86591b9e796cc19e626cf09e60f45a9deb9d439de491ff9dd97e959dc0a26d9d861ad39cee05e09ce2885c9ccdfc249ca6bdbc9c4ff64e9c33cacc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a7f96a99a31aaa69a2c96739a00e6e399d4553f9972845b98fd6fd798a6ec68986d76a9
  | 7, 9 => 0xbc327097bc1d1430bbb7e986bb5f66ffbb389c78bab4727aba47a138ba11faf3b9daa94fb9653685b95ca379b91fed18b8db3bf4b8b93da7b8a0b45ab7f96484b7eab95db7aa7e56b7794bf6b749d50ab6e02c80b5e0fc76b5c668b8b40748eeb258d772b2383e46b19e29acb1838f47b158ad0fb14a7c74b0bd8805b0b62913b0b06ff8b03b1c5fb0316723b01ce2bfafe37ca7afd73875af99e6ccaf359018af0a244eaec62742ae08364cad7136f2ad4ca7d7acd99b96acab5189ac911da0ac584a90aba7945fab6f0361aaf0fd8baabb0592aa7319c3aa6baa8baa454a00a9ffad1da9bb98f1a99d0106a9536d8da8fc3611a8aceb64a8a1ee20a88cec01
  | 7, 10 => 0xce16f6e3cdef810bcdc8ba32cdc54d36cd52d7cdcc3c097fcbdb705fcb78c448cae5370fcad7f953ca94fea2ca58f0c3ca446c1ac9d81675c9ad816cc98e47ffc972257ac90dcec6c8fabac6c87c4895c8357a45c82a4e78c7abb727c796c13fc75b6fd1c708d5a6c692210fc68acfd0c66c1ee5c5ca4838c58557c3c5825014c4fc5645c4cca2acc43bc065c3d7ebcbc3827a75c3753fb4c3101f35c2d474bfc2a56d3fc2157f87c2100adec18ac36bc182a07dc181f24ec169a7a0c11b76cfc08ae272c088584ac0716189c0701b3dc060a091c02871dec026c9e4bff74d00bfb0bb14bf75efa6bebd2cbbbe769f18be620e8cbdf4d4f6bd15572dbd015709
  | 7, 11 => 0xe183f5d5e173acfee10d9320e010dfbadf890945df1b03fddee0cbf0de7c5035de53bb01de355179ddb2f137dd93ff54dd44ebefdd3b2710dcf66048dccedae9dc851221dc06615adb7c6105db4ac3addb2c04c2db27b5cbdb1575efdae1e332dabcacbbdab6ff36da7c779cda2371fdda067d68d982c8fbd97c8480d916e5cfd909d060d8a4034ad830d4bfd80e38fad7fdd228d7c3a15ed71460e3d6a4388cd673bc16d6363344d5f72ec6d5d1e85ed5caa58dd50030ebd45c4130d43a869fd35f5289d358ca24d2cbc550d2c7c583d2b37aa2d2925225d278f308d271ba71d24ac501d175aa0ed111535ad0bc3a17cff609b7cf1a6defcef2f817cedaf033
  | 7, 12 => 0xf542c7dcf4fa5cf0f46969daf3caa704f3b2e47ff3181916f2c3d571f1dccc71f183bd6ff0ef3257f07125e4f071128bf05ab396ef2e9b0fef2e4d3def1c2e8feeca28f2ee18b783ee12c54dedacebaced876edbed69ac1eed6973f8ed1e51c1ece046c1ecdb2a90ec663512ec4ae460ec43e29bec01c0ebebf3dd49eb5f51f7eb406b8feace13c6eac36ef1eab44034eaac3b0bea5d0618ea57a2c0e9e3dfc4e9a376e3e9877a69e9430aa7e8f3ed30e8a202a5e7f44a52e7baf5ffe78c552be7311744e72b167be6527f1ce604fcffe5f93c5de5f2c308e558f2b9e50d18f3e45de151e3412cc1e2fd486de2e2b38ee2a22ed1e2760958e1f09bdde1edd638
  | 7, 13 => 0xffcabaaeffb3f673ff731af6ff123350ff0a3806fee73185fee14d72febb539efe971ab2fdf4a2a0fdcf547afdbd35ccfd76da79fcd4c3e5fcbe9363fc4e4806fc327fb3fc0ab35bfae9475ffae4e9d8fab21684faa3a2ccfa4e329afa359d84fa02b812f9ef9b5ef92dd199f8ec2452f8037aa5f75ba0adf61649e1f5ccb364f582bca8
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f582bca8ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b91fed18b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e4df67c8446d9577144efaef6448b58423f5575473ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccca000a000a000a000ffaaffaa00000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffff00000000ffcc0000ff000000f0a0f0a0a0a0a0a0
  | 0, 1 => 0xff000000ff000000fcccf000fcccf000ffcc0000ffcc0000ff00ff00ff00ff00a0a0a0a0a0a0a0a0fffff0f000000000ffff0000ffff0000ffa0ffa0ffa0ffa0
  | 0, 2 => 0xf0f0f0f0f0f00000ffec0000ffec0000ecec0000ecec0000fff0f0f0ff000000cccc0000cccc0000ffccff0000000000f0f0f0f000000000f000f000f000f000
  | 0, 3 => 0xf0f0f0f0f000f000fffcf0f000000000f0a0f0a0f0a0f0a0aa00aa00aa00aa00fa00fa00fa00fa00ff00f000ff000000ffff000000000000ffccff00ff00ff00
  | 0, 4 => 0xffccffcc00000000f0a0f0a0f000f000aaa8a0a0aaa8a0a00fff0fff0fff0fffffcc000000000000f0f0f0f0f0c00000ffaaffaaaaaaaaaaffcc0000f0c00000
  | 0, 5 => 0xaaa0aaa0aaa0aaa0f0c00000f0c00000eecceeccaa00aa00ffecffec000000000033ffff0033ffffffccffccff00ff00ff00f000ff00f0005f5f5f5f5f5f5f5f
  | 0, 6 => 0xffccffccffccffccffff0000ff0000000f0f0f0ff0f0f0f0f0f00000f0f00000ffccff00ffccff003333333333333333aaaaaaaaaa00aa0000000000ffffffff
  | 0, 7 => 0xc3c3c3c3c3c3c3c35555555555555555cccc000000000000ffccffccccccccccff00ff0000000000cccccccc0000000055555555aaaaaaaaff00fa00ff00fa00
  | 0, 8 => 0xffecffecffecffecfffff0f0fffff0f05050505050505050ffcc0000eecc00000000ffff0000ffffff00ff00f000f000ccccccccc0c0c0c0cccc3333cccc3333
  | 0, 9 => 0xffff0000a0a00000afafafafafafafaf0f5f0f5f5f5f5f5faaaaa0a0aaaaa0a0ffff0000f0f00000ff0fff0fff0fff0f0f0f0f0f0f0f0f0fffccfcccffccfccc
  | 0, 10 => 0xfffcfffc00000000ffff0000f0000000ffaaffaaff00ff00aaaaaaaaaaaa0000aaaaaaaaaa88aa88fff0fff0fff0fff0ff0000ffff0000ff5a5a5a5a5a5a5a5a
  | 0, 11 => 0xffffffff000000000f0fffffffffcccccccccc00cc00ecececececececec0033ffff00ffffffffaaffaaffaaffaaf0f0f0f0f0000000fffffffff0f0f0f0
  | 0, 12 => 0xff00f000f000f000f0f0f0f00f0f0f0ffffff0f0ffff00000f0ff0f00f0ff0f0fffff000ffff000000ff00ff00ff00ffffff0000aaaa0000cc33cc33cc33cc33
  | 0, 13 => 0xa0a0f0a0a0a0f0a0003300ff003300ffccccc0c00000000000ff00ffff00ff00ffcc0000ffff00000f0fffff0f0fffffff00ff00aa00aa00f0f0f0f0f0c0f0c0
  | 0, 14 => 0xffccffccaa88aa88fff0fff000000000a5a5a5a5a5a5a5a5003300ff00ff00ffffffffffaaaaaaaaaaaaaaaa00000000f0c0f0c0f0c0f0c0ff00ff00ff000000
  | 0, 15 => 0xffcc0000fccc0000aaaa5555aaaa5555ffeeffee00000000a0a0a0a0a0a00000ccccc0c0ccccc0c0ffeeaaaaaaaaaaaa0f0f0f0f0f0fffffffa0ffa0a0a0a0a0
  | 1, 0 => 0xa8a8a8a8a8a8a8a8aaaaaaaaa0a0a0a0fffff000fffff000ffcc0000aa880000fffcf0f0fffcf0f0aaa8aaa8aaa8aaa8aa88aa88aa88aa88ffffffffff00ff00
  | 1, 1 => 0xff00ff00cc00cc00ffff00000000ffffffcc0000ffc00000ececa0a0a0a0a0a0ffffffffffff0000f0f0f0f0a0a0a0a000ffffff00ffffff0ff00ff00ff00ff0
  | 1, 2 => 0xf0f00f0ff0f00f0ffffcf0f0f0f0f0f0cccc0000c0c00000aaaaaaaa5555555500ff0fff00ff0fff0000ffffffffffffcccccccccccc000000f000f000f000f0
  | 1, 3 => 0xff00ff0000ff00ffffffff00ffffff0055aa55aa55aa55aa9999999999999999ffccccccffccccccf00ff00ff00ff00f00ffff0000ffff00fc00fc00fc00fc00
  | 1, 4 => 0x33003300330033cccccccc888888880f0f0f0fffffffff0000ffff0f0fffffffccff00cccc0000f0e0f0e0f0e0f0e0ffeeaaaaffeeaaaaaa880000aa880000
  | 1, 5 => 0xcccccccc33333333f0f0f0f0a0a00000fcecfcecececececfffffafa00000000ffffff00ff00ff00aaaaaaaaaa880000ffffffffffcc0000aa55aa55aa55aa55
  | 1, 6 => 0x3333ffff00000000ccccffffccccffff0033003300ff00ffffccffccf0c0f0c05555aaaa5555aaaaffccf0c0ffccf0c0ffcc0000ff880000fafafafafafafafa
  | 1, 7 => 0xfff0f0f0f0f0f0f03333ffff3333ffffecececec00000000ff005500ff0055000f0f0f0f0f0f0000ff33ff33ff33ff33ffff0000aa000000ffffffffa0a0a0a0
  | 1, 8 => 0xffff0f0fffff0f0f0f0f00000f0f0000f0f0f0f0f0f0ffffeecccccceeccccccfffffffff0f000000000ffcc0000ffccfffffafafffffafaeecceecceecceecc
  | 1, 9 => 0x3333333300000000aaaaafafaaaaafafaaaa00aaaaaa00aaffff0000ffcc0000aaaa0000aaaa0000fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0ccccccccffffffff
  | 1, 10 => 0xf0f0f0a0f0f0f0a0cccccccceeeeeeeeffff0033ffff0033fffc0000fffc0000ffffccccffffccccff00ff00ffffffff00000000ff00ff0000ff00ff00f000f0
  | 1, 11 => 0xf0fff0fff0fff0ffffffaaaaffffaaaa33333333333300000333033303330333ffffffffffccffcca0a0a0a0a000a000aaaaaaaaafafafaffff00000fff00000
  | 1, 12 => 0x55550000555533333333fffffffffffcfffcfffcfffcffccffcceecceecceeeceeeceeeceeeccccceeeecccceeeecfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c
  | 1, 13 => 0xa8a0a8a0a8a0a8a0afafafafaaaaaaaa0000ffff5555ffff5555ffff5555ffffff00ff00ff00ffff3333000033330000a8a8a0a0a8a8a0a0a8a8a8a8a0a0a0a0
  | 1, 14 => 0xff00cc00ff00cc003333303033333030ffccffccffc0ffc0ffffffffccccccccffa0ffa00000000000cc00cc00cc00ccffccffccffccccccff00ff00ee00ee00
  | 1, 15 => 0xfff0f0f0fff0f0f0cccccc00cccccc00ccccccffccccccffcc00cc00cc00cc0000000f0f00000f0f3333333333003300ffffffff555555555555555500000000
  | 2, 0 => 0xccccfcfcccccfcfc0f0f0f0f00000000ff00ff0fff00ff0feecceecc00000000ccccccccffffccccf0f0f0f0f0f0f0003333333330303030eecc0000eecc0000
  | 2, 1 => 0xccccffff0000fffff8f8f8f8f8f8f8f8f0f0f0f0f0a0f0a0ffffffffaaaa0000ffffff00ffff0000ffffffffff000000eeeeeeeeeeeeeeeeccccffff00000000
  | 2, 2 => 0xcccc8888cccc8888fccc0000fccc00005555555555005500afaaafaaafaaafaaff00ffaaff00ffaaff33ff3300000000f5f5f0f0f5f5f0f0ffffaaaaffff0000
  | 2, 3 => 0xfcccfcccf000f00000ff00ff55ff55ffff00ff00ff55ff55fcecfcecfcecfcecfcccfcccfcccfcccccccffffcccccccc0000ffff0000aaaa1313131313131313
  | 2, 4 => 0xccccffccccccffcceecceeccccccccccccccccccffccffccffcc0000cccc0000ddccddccddccddcca0aaa0aaa0aaa0aaaaaaaaaaffffffff00000000aaaaaaaa
  | 2, 5 => 0xffffffff00ff00ff00ff00ff00000000555555555f5f5f5fececececccccccccababababababababffff0000fafa0000f0f0f000f0f0f000ff00ff00a000a000
  | 2, 6 => 0xaaaaa8a8aaaaa8a84c4c4c4c4c4c4c4caaffaaffaaffaaff00aa00aa00aa00aa0055005500550055ccccffffffffffffffccff88ffccff880f000f000f000f00
  | 2, 7 => 0x5555000055550000ffffffff0000ffff0000ffff00000000f000f000000000000033003333333333fffffff000000000f0f0f0f0f0fff0fffffffffff000f000
  | 2, 8 => 0xffccffccff88ff88cccc0000ffffffffcccc0000ffff0000f0f5f0f5f0f5f0f5ecccecccecccecccffa0ffa0ff00ff00f5f5f5f5f5f5f5f5ffff5555ffff5555
  | 2, 9 => 0xcfcccfcccfcccfcccccccccc0000ccccc0ccc0ccc0ccc0cc8888888888888888ffffffffaa00aa00f0f0f0f0ffffffffff330000ff330000cccc0000cc000000
  | 2, 10 => 0xaaaaaaaaaaaaa0a088cc88cc88cc88ccfaaafaaaaaaaaaaaffffffccffffffccccccccccccffccff00ff00ffffffffffeeccaa00eeccaa00afafaaaaafafaaaa
  | 2, 11 => 0xa0a0a0a000000000000000ff000000ffffffa0a0ffffa0a0fffff0f0f0f0f0f055555f5f55555f5f0303030303030303ccccccccfcfcfcfcffff00ffffff00ff
  | 2, 12 => 0xccffccffccffccffffcceeccffcceeccffccffc0ffccffc0a0a0a0a0aaaaaaaa00ff00ff00ffffffffccccccff000000cccc8080cccc80800000000000ff00ff
  | 2, 13 => 0x55555555ffffffff3333333322222222ffff0000ffaa0000ececececa0a0a0a000ff00ff00ff000000ff00ff0fff0fff0000ffff00ffffff555555555555ffff
  | 2, 14 => 0xf0f0f0f0e0e0e0e0ff00ffffff00ffff0000ff000000ff00ffccffccffffffffececa0a0ececa0a0cccccccc00cc00cc000000000f0f0f0fa0a0f0f0a0a0f0f0
  | 2, 15 => 0x5757575757575757ff00ff00f0000000aaaaaaaaa8a8a8a8aaaaaaaaaaaaaa00aaaaaaaaaaaa8888ff00ff00ff00cc00ffffffaa00000000aaaaaaaaa0a00000
  | 3, 0 => 0x55555555505050500055005555555555ffff0000fff00000fafafafaf0f0f0f0cccc000088880000aaaaffaaaaaaffaaaaaaaaaaaaaaffffff00ff00ff00aa00
  | 3, 1 => 0xffccccccccccccccffffa0a0ffff0000aaafaaafaaafaaafffaaaaaaaaaaaaaa0000cccc0000ccccff00ff00ff00f00000330000003300000f0f0f0f0a0a0a0a
  | 3, 2 => 0x3333222233332222feccfeccfeccfecc8080808080808080ffccffccfcccfcccffff0000ffff55550000f0f00000f0f0ff0cff0cff0cff0ca0a00000a0a00000
  | 3, 3 => 0x555f555f555f555f00000000fffff0f0ffffffff00000f0f00cc000000cc00000f0f0f0f0fff0fff0f0f0f0f5f5f5f5fffff0000ffff00ff000f000f000f000f
  | 3, 4 => 0xccccccccccccffffffee0000ffee0000000000000000ffff55ff55ff55ff55ffff00ff00fa00fa0033330000000000005555505055555050f0f0f0f0f5f5f5f5
  | 3, 5 => 0xffccaa88ffccaa88003300330000000000000000f0f0f0f0aaaaaaaaaaffaaffffccffccffcc0000ccccccccddddddddffcccccc00000000fffffcfc00000000
  | 3, 6 => 0xffffaaaaaaaaaaaa00ff000000ff000000aa00aaaaaaaaaa00330033ffffffff00000000cccccccccccc00cccccc00ccaaaaa0a0a0a0a0a0ffccffffffccffff
  | 3, 7 => 0x55555555fff0fff0f0f0f0f0aaa0aaa0aa00aa000000ffff0000ff0033330000ffff0000ececccccececccccffff0000ffffffff00000000ffff0000
  | 3, 8 => 0xa0a0aaaaa0a0aaaacccccccc0c0c0c0caaaaaaaaaa000000ff55ff55ff55ff555500550055005500ffaa0000ffaa0000ff00fc00ff00fc00aaaaaaaaaaa0aaa0
  | 3, 9 => 0x33333300333333005454545454545454fcccfcccccccccccffeeffeeffeeffeeffff0000ffff0f0ffcfcf0f0fcfcf0f0cccccccccfcfcfcff0f0fffff0f0ffff
  | 3, 10 => 0xffff0000fcfc0000aeaeaeaeaeaeaeae00ff00f000ff00f0f0f0f0f0a000a000fff0fff0ff00ff00fafaf0f0fafaf0f00a0a0a0a0a0a0a0a1133113311331133
  | 3, 11 => 0xfafafafa00000000ff55ff55555555550000ffff0000f0f0f0f0f0f0c0c0c0c0cccccccc80808080cccc0000ccccccccaaaaa0a0aaaa0000cccccfcfcccccfcf
  | 3, 12 => 0x5555555555ff55ffccccddddccccddddffff0000eeee0000f0f0f0f0f0f0a0a0aaaaaaaaa000a000e0e0e0e0e0e0e0e0dddddddddddddddd4444444444444444
  | 3, 13 => 0xcccc0c0ccccc0c0c0033333300333333ff33ff00ff33ff005550555055505550ff00ff00ff0fff0faaa0a0a0aaa0a0a0aa000000aa0000000f0f0f0f0f000f00
  | 3, 14 => 0xf0a0f0a0f0a0f0afcccccccfccccccc0000333300003333cccc4444cccc4444faaafaaafaaafaaaff00ff00fc00fc0000cc00cc00000000ffffff0000000000
  | 3, 15 => 0xaaa0aaa0a0a0a0a0ee00ee00ee00ee00f0f0f0f0f0f0c0c0ffccffccffccff00aaaaffffaaaaffff0000aaaa0000aaaa0f5f0f5f0f5f0f5ffafafafaaaaaaaaa
  | 4, 0 => 0xffffffff0f0f0f0ffaf0faf0faf0faf00000000033333333ffffaaaa00000000aaaaaaa0aaaaaaa01111111111111111ff00ff00aa000000b3b3b3b3b3b3b3b3
  | 4, 1 => 0xfffffffffafafafaaaaaaa00aaaaaa0000ff00ff00aa00aacccccccc444444445555555555550000fcccfccc00000000ff33ff33ff00ff000505050505050505
  | 4, 2 => 0xffffccccffff0000ffffc0c0ffffc0c033003300330033003030303030303030ffffffffcccc0000fefefefefefefefeaaaaaaaa88888888fcfcfcfccccccccc
  | 4, 3 => 0xffffffffffffff00ffffaa00ffffaa00fcfc0000fcfc0000ffff8888ffff8888eeaaeeaaeeaaeeaaff88ff88ff88ff882222222222222222ffffffffcc00cc00
  | 4, 4 => 0xffffcccc00000000ffaaaaaaffaaaaaaffffffaaffffffaaeeeeeeeeaaaaaaaafcfcccccfcfcccccfafaaaaafafaaaaaffffffffc0c0c0c0f0f0000000000000
  | 4, 5 => 0xffffffffffffaaaafcfcfcfcf0f0f0f0fafa0000fafa0000ffffffffeeeeeeeeffffffff88888888ffff0000cccc0000fff0ff00fff0ff00fffafffafffafffa
  | 4, 6 => 0xeeeeaaaaeeeeaaaafffffffffff0fff0fcfcfcfc00000000fcf0fcf0fcf0fcf0ffffcc00ffffcc00ffffffffffffccccf0f0a0a0f0f0a0a0eeeeeeee00000000
  | 4, 7 => 0xfffffffffffff0f0eeee0000eeee0000aaaa000000000000fffffff0fffffff0fffffffffcfcfcfcffffffffffaaffaaeeeeeeeecccccccceaeaeaeaeaeaeaea
  | 4, 8 => 0xffc0ffc0ffc0ffc0f0f0c0c0f0f0c0c0f0000000f0000000aa00aa0000000000aaaa8888aaaa8888fffffcfcfffffcfcff00000000000000ffffeeeeffffeeee
  | 4, 9 => 0xffffccccccccccccff00aa00ff00aa00ffaaff00ffaaff00eeeecccceeeecccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x200301100d0000241207c034000020341002d0000780d0300b4000020341d0710000080d06c0b4000020681302d0000641805c034000020581002d0000280c0540b4008140301302d409048110400350000203c0e02d0000280d0300b4028090200701940000405010034
  | 4, 0, 1 => 0x20a41502d0000780d04003400009014040b50000242c0400b4000020400b0ad000008090a8004000020342902d0000080f000134000020340c0010000080d0402840000909c2600d0000080d040254000020340b09100008c0c088034000020041d00d00000801084044
  | 4, 0, 2 => 0x24120103140000d0400b0c10090480c0440b500002034100bd000008010400b40001e0302e00d0000080d098034
  | 5, 0, 0 => 0x20240c000135000020243c0400b500009014040e81c5000090ec1f0e80350000a0303404c035000090300401c395000020243801c0b5000020cc0f01003500002024370a40b5000020d833010035008090480c0100b6000090300700c3550000a0a43401c03500002024330400b5000020580c0100b50000a0240c02c325
  | 5, 0, 1 => 0x4b0301100c325000020344a00c495000020242904c0b500002024480a40b500002024470400b50080c03c1104c0b6008460240801c066000020340c010455000021100c010035000020dc1002c43500009108111040350000203004100035000020341001c0b5000020240c0fc035000020040c0103e500019030170f4035
  | 5, 0, 2 => 0x21480d040035000021440401c0350000203c1004c0b500002024180103e5000020340c0400b5000020240c01c5050004f0301101c0b5000020240f000075000020340c138495000020300400c2b5000020340c0f8495000021180d0300b50004b0301101c0b5000020240c01c4d50000202433010315000020340c0104c5
  | 5, 0, 3 => 0x20345a0101c5000190305901c035000580340c044035000570340c010035000020340c0100b5000560301101c035000021180c0540b5000020242a0400b5000020240c0000750000203455010035000190301701c545000090b00c0100350000909c0c0440b50000a0303401c0350000909c0c0105350000202437098035
  | 5, 0, 4 => 0xa0340c01003500002034040f8625000020040c010035000021840c0740750000202404180035000190dc0c05c035000190301701c3e50000c0100700c5f5000090300702c5e5000090ec0417431500002024370402f50000d030040f83050000a0240c1700b5000020242901c0b5000020340c010315000020300400c5b5
  | 5, 0, 5 => 0x909c0c1a0035008090cc11040036008140300404c036000020246701c0b5000090306601c035000190301704c035000020340c00c495000021940c04c0b5000020480f0100350000a0240702c6250000a0240c0e80b5000020243c030005000020300700c6450000203c0e010035000020341000c0b50000218c0c01c0b5
  | 5, 0, 6 => 0x915c0c1c40350004b0440700c6250004b030110e80350000203470010035000020240c01c6f5000020340c010255000360ec0401c31500002034040403e50000203c0400c6e5000020045a0100350000a030341b4035000090dc1002c305000090100700c6c5000021ac0c0100350000a0300700c6a50000202469074075
  | 5, 0, 7 => 0x80d0400b40000202478040075000020680404c035000190301701c0350000a0303401c4c5000091dc0c0107250000d0300400c305000020340c010285000091d8100e8035000020240c01c755000020240400c745000020cc0f0100b5000730340c0107250080904804040036000020340c0440b5000020340c010535
  | 5, 0, 8 => 0x20340c1c40b5000091a4040e8725000020300001c435000800343b010035000021fc42010035000020300401c7e50007d0340c010035000020300402c2b5000190301701c7c5000020340400c6250000a0240c1ec0b5000020242901c285000020600d010035000020341b010035000021e80d030045000190300700c795
  | 5, 0, 9 => 0x4b0301101c865000022140f01c0b5000022100c0100350001e0340c010035000020a40702c4350000909c110400350000220c0d0300b5000020340c010825000020240c000325000090b00c0100b5000090a8050100350000a0303401c0b50000909c0c07c0350000a0303400c325000020cc0f00c495000091f40c010815
  | 5, 0, 10 => 0x20240c0108c50008b06418010035000020340c0108650003303c0400c30500002024270400b50000a024370300b5000020243307c035000020040c0100b5000610308a01c72500002030031242b5000020cc0400c895000020240700c885000020242902c3250000203404040035000020340c010875000020340c1a0035
  | 5, 0, 11 => 0x20240c0380b5000090ec040e83150001903017244035000021fc0c010035000020340c02c495000020340c0102f50000a0242901c0b5000020340400c245000020340400c905000020600f010035000020348f0100350008e0300401c035000020600400c435000020d818010035000022340c010035000020340c228035
  | 5, 0, 12 => 0x4b1081101c035000020340c0105450000c010030ac305000022580d0300350004b0dc0c0440350004b0301101c3e50004b03011254035000090300401c945000020800c010035000191c00401c545000020240702c93500002024180100b500002030071bc4350000a0240c04c0b5000611a40401c7250000c05c0700c925
  | 5, 0, 13 => 0xd0300402c305000020249a01c035000090300001c3050004b0301104c035000020344a010035000020100700c9950000203411040035000090ec1f17403500002010031882b50000c0d00700c5e50000203498010035000020309701c035000020340c07c035000020040c00c49500009108110e80350000203469010035
  | 5, 0, 14 => 0x20241800c495000020240001c6250000a0240c01c0b5000020580c010035000020240c0003a50000203442010035000020243706c0b50000a0d00700c625008090500c01c0b60000a030340e8035000020249b0400b5000190301701c0b5000020340c0104e500002024291700b5000020340c0103e5000190301700c325
  | 5, 0, 15 => 0x4b03011104035000020340c288035000010300400c30500002024290e80b5000022840c010a05000020101000c2b5000800243b0000750000927c0401c0350000203429010035000022780101003500002024370741c5000650640c01c0b5000020240401c9d5000020340402c625000020240c0109c5000090a40702c305
  | 5, 1, 0 => 0x20241002ca750000203421030045000091a404298725000020241a01c0b50004b0300700ca550000d0300312430500002024370400b5000020240d0400b50000220c0d0400350004b0301101c035000020040400c6250000c0440700ca450000228c0f010035000360ec1f01c0350000206001010035028090200c01c0b6
  | 5, 1, 1 => 0xa030341ec035000610140c010075000020242a08404500002034031246250006b0300400c305000022ac0d010035000020340c010aa5000a908c0c0100350000203c1d04c035000090600400c305000020340c074035000020240401ca85000020840f010135000020340c08803500002034040400b50004f0301101c035
  | 5, 1, 2 => 0x9030042bc03500019030ae01c03500002024291ec0b5000020240c2b4005000020340c05c035000020243702c2450000a0240c1b40b5000020cc0f0103e5000020043b0100350000200404040035000020340c010035000191c01701c035000020242a074035000ac0240c01c0b500002110690100350000220c0c0b8035
  | 5, 1, 3 => 0x909c5501003500002024b20300b5028090300702c066000020245a0102d5024120300404403600002030040f82b500002024690000750001905c0700c62500019030170e8035000022c40c01003500080024120100350000d010031883050000a0240c01c285000020340c2c00b5000020341000c495000020dc0d0400b5
  | 5, 1, 4 => 0xd0101000c3050000909c0c01031500002024370300050000202437040285000092d00c044035000020300401cb350000a0300702c4350000a0dc0c0d00350000a0303401c3e5008090cc0c0440b6
  | 6, 0, 0 => 0x2024bc010070f980000809030b00e80b6000020240c01c032ed800008092e80c0100b6000020240c0000700d800008b90300401c036000b80240c010071c98000080909c0c010036000020240c01c4e02d800008090300404c866000020240c010032dd80000809030042d83e6000020300f04c03125800008090300400cb5600002024520400702d8001600c0440700c436
  | 6, 0, 1 => 0x20240c01007209800008090300431003600002024370300415180030c090301101c036000020300401c03309800008c10240c01c0b600002024180300400d800008610300404c036000020340c0100302d8000080c010c000c43600002024bf0300700d8020643b03c0401c037000020240400cbe18980000809030042f40b600002024b001c0b189800008090308a04c036
  | 6, 0, 2 => 0x9030c800c490c1800008090300402c3260000231c0c01c033198000080c010070c4436000000083303c0400d400008090cc0400c626000090103a00c620c1800008090dc69010036000020240c228a600d8000089e0dc0f010036000020d80c010070c580000809030c501c036000090f00c010030c1800008091a40401c3e6000022780f010070f98000085a01007070436
  | 6, 0, 3 => 0x20340c0102e00d800008090a80c00c496000020240c24403125800008090dc0c07c036000580240c0440702d8000340c0100700c306000023300c0100700d800028090300401c4c6000020240c04c0b125800008090300404c2f6000020240c07c070f98020240c0400732c0b7000021840c010a600d800160090301100c32600002030ca3240310d800008090302601c036
  | 6, 0, 4 => 0x20245a0101c0c9800024d20100700cd1600002028090300702d800008090100700cd06000020240c0100333d800008090300401cce6000020240c0100721d800008090a40700c0b6000370300400c430c1800008090306801c036000020240c01c451258001180a0240c01c0b60000c010070f8430c1800008090300401ccd600002024372600400d8002000202433010036
  | 6, 0, 5 => 0x20240c328c902d800008090dc4a010036000020300404c03225800008090300401cd96000023600c0101300d80000809030d701c036008090cc0c0101100dc000240c010d600c306000020243c0100318980000809030040c4326000023540c0100700d800008090dc1104003600002024b20300400d800008d40300401c0360000234c0c0101302d80000809030043000b6
  | 6, 0, 6 => 0x90dc0c0100b0c1800008de0dc0c010cb6000020240c010131518000280c0100700c436000020240c010033758000083701003188436000020245a010c0071800008090300400cdc600002010070f86210d80036c0909c0c010036000020240c07c073698000080c0103a0f8436000020340401c031898000240c0103e0c8306000020340c0103a00d8000080903007130496
  | 6, 0, 7 => 0x21845a0300401d800008091080401c3e6000020240c0103e29d800008090300438c036000020245a0308a01d800200090f03b010036000020240c010e200d800008091a40404c036000022780f0101300d800008090dc0c0104e6000020240c0104121980000809030e100ce060000202437030040f9800008090340c0103e600002024df01c032418000089e0340c010036
  | 6, 0, 8 => 0x20240c010073a5800008090103e0c8626000020240c0103a3a18000080c0100732ce76000020240c0103e3998000082a0040c010036000023940d0300400d800008090301001c2f6000020240c010c800d800008090301f04c0360008b0640c01c03125800008460303401c03600002024700109100d800008093906901003600002024371080400d8000240c0105d00c306
  | 6, 0, 9 => 0x2024330101000d800008090300401cef600002024370100b18980000809030073b8496000020300401c033b58000080c01c03124436000020d80c01c031258000300f0101300c3060000a0240c010030c9800008de0300401cec600002024eb0100700d80000809030033a8496000020240c044070a18000300404c0310c306000000080c010030ad400008091a404298036
  | 6, 0, 10 => 0x2024370a40400d800008090308a01c03600002030f70101300d800008090300400cf6600002278090a80400d800008090a40401c3e600002024f50300400d800008092e80c00c496000f4024040e803189802024f30300401c0b7000020300400cf210d800008093c40c010036000020240c01007219800008093c00401c0360000209c0d0300400d800028090300401c0b6
  | 6, 0, 11 => 0x22780f010fe00d800008de0300404ccb6000020240c010fd00d80000837010fc00c43600002024211a40401d800008090200401c066000c30640c0100700d8000080404c03188436000020240c01c0b3ed8000080d0300400c626000020240c010033e98003e4090300401cf8600002024380100700d800008610300401c0360000212c0c0440700d800008090105d00c626
  | 6, 0, 12 => 0x90300401c450c18002e0090301101c036000020240c010070bd8000000a0303401c035000091d80c0103a00d800200020340c010036000020240c010131398000080903004400036000020243c0101000d8000242a0300400c3060000903004244030c1800008090300404c3e600002024ff0400700d8000080f0101300c626000090300404c0b0c180000809030030c8496
  | 6, 0, 13 => 0x20240c0110400d8000080926c0c010036000800243b0105d00d8002a4020340c01003600000008090300001d40000809030042983e600002034040400700d8000240c0110300c306000020240c4080700d800008091080404c0360008b064700100700d800008090300400d016000020240c0100b3c9800008460240c1700b60000202437030a200d800008090300702c496
  | 6, 0, 14 => 0x21c00401c0310d8000080903004420036000020240c0110700d800008091d81001c036000021840c010071c98000240432003188306000000080d0300402d400008091e00c01007600002024b40300400d800008090308a01c7260000234c0c04c03125800008090300702d066000020245a1a40401d800008370101000c436000020240c30003125800008094140401c036
  | 6, 0, 15 => 0x10c0640c0100700d80022c020340c01003600002024480a40400d800118090300702c306000020240c0103a115800008090a80400c6260000242c0f0100700d800008090109100c6260010a0243b0100700d8020300f0101104c0370000202437010fc02d80000809030070c4496000090300401c4c0c1800008090101302c626000020340c0110900d8000080916807070496
  | 6, 1, 0 => 0x90dc0c00c490c1800009100300401ccb6000020300443c0310d8000240c01c4e124306000020240c4380702d800008092f00401c03600009030070f8490c1800008090a40404c036000730300401c7210d8000244b0301101c03600002064700100700d8000080c0440702c436000020240401c4518980000809030042d8036000020240c0405c02d800008090310d01c036
  | 6, 1, 1 => 0x2024690100700d8000089e03c0401c03600002024370101002d80000809030044248160000202470010030c9800008090dc21030046000020340c010fc00d800008460340c010036000020240c010fe0f9800000020242901c0b50004b030040440700d800008094480c010036000020dc0d030040f9800008090311101c3e6000020240c010071518000080c0105c00c436
  | 6, 1, 2 => 0x20300445c0310d800008460240702c626000090300400cea0c1800008090301f01c036000020240c4580400d800008090301102c32600002118090303a02d800008090dc0c074036000020240c01007455800008091c00401c0b6000020240401c4c1898000240c0400702c306000020240c074070f980000809030040e84c6000020240c01d141258000080944c0401c036
  | 6, 1, 3 => 0x20240c0e84e125800008650303401c03600002024070f849189800008090311c074036000020240c46c1002d800024520400700c306000020240c0e83e1258000300401c0310c306000020240c0111a00d8000d80c0100700c306000020240c05c071518001cc09030041c8326000020300401c2810d8000080c0100700d196000020340c0100332d800008090300400d186
  | 6, 1, 4 => 0x203c040401300d800008090300401d226000090300401d21481800008090103e188f2600002024a30300400d800028090300700c496000092e80c010030c180000809030041043e6000020243700c491898000080d0303b010036000020240713849189800008090311f010036000022ac090dc0400d8000080d03004040036000020240401c03479800008094740401c036
  | 6, 1, 5 => 0x2025240300400d80000809030040a0326000020240c1640700d800008091a40401c72600002024420104100d800008090400702c6260008b0640401c0318980000809030100e80b60008b0640c0103a00d800008091491b040036000020311b0100310d800008090300448c3e600002024df01c0b1898000083b03c0404c03600000008010300400d40000809030041700b6
  | 6, 1, 6 => 0x90301300c490c1800008a10340c010036000020240c4a40702d8000080401c0318843600002024520403a00d800008090300445c0b6000020d80401c03189800024190301101c0b600002030040e80310d800008094a00401c0b6000020240c0112700d8000080903004498036000090300400c320c180000836030040e80360000903004494030c180000809010033a8626
  | 6, 1, 7 => 0x20244a01c034c1800008090dc0c010036000020240d0300400d800008460300700c6a6000020240c01007139800008092e80400c62600002024210300404d8004bc090100700d2e6000020240c010074b580000809030044b00b6000020240c010070f9800008090300401d2b6000090300401c0b0c1800008de0300401ccb60000909c0c0101100d8000092a0300401c036
  | 6, 1, 8 => 0x226c0d0300400d80034c0c0101300c30600002024420100700d8000240c010c000c306000020240c0100329d80000809010074d5346000020240401c1c4cd800008090301d04c036000020240c46c0402d8000084b0300400c326000020242a0ec0400d8000080903003124f26000020240c0113200d800008090a80404003600002024230300400d800008094c40c010036
  | 6, 1, 9 => 0x20240c4e40700d8004e0090301101c036000090300401c310c18002003b0100700c436000020240400c32189800200360ec0401c036000020240c05c070f9800000020340c00c495000020240c010074dd8000245a010070703060005812c0c0440700d8000084b0300401c0b600002024e50307100d80036c020340c010036000020240c4700400d800008090300402d366
  | 6, 1, 10 => 0x20240c010073698000080c010b60f84360013e0300401c034f58000084f0300401c0b6000580241101c03189800008090dcfc00c496008090ec0f0103a00dc00008090313c01c0b6000020240401c0b189800008090300400d3b60013a0240c0100700d80016009030110e8036000020241300c4918980000809030040e80b600009030ca324030c1800008090dc0c05c036
  | 6, 1, 11 => 0x90300401c0317980000809030040e831600002024370400312580000809030040f8be6000800243b010030c980000809168040e81c60000234c0404c0318980000809010c000c626000020240c0114300d800008095080401c0b600002024290100700d8000000202418010035000020240c04407219800008090314101c4560000209c0c0100310d800009400300401d3f6
  | 6, 1, 12 => 0x20243b0400702d8000240401c3e1883060000903004514030c1800008090cc0c0103e6000020240c2880700d8000240c0103a0f830600073008090301d01d8000080c0100b0c8436000020247001c03125800008090840f010076000800243b0100702d80000809328c900c626000020240c5100700d80000809010070c462600002024480300400d800008090dc0c2c00b6
  | 6, 1, 13 => 0x20240c5280702d800008090305c00c496000020300400ccf10d800008360ec0401c036000020300401c8710d8001cc09030071c849600002025490300400d8000080909c0c0100b60000226c0c0101300d8000083603004520036000090dc0400c620c1800008090300405403600002024e40300400d8000080903c1d01c03600002025470300400d8000240c0114600c306
  | 6, 1, 14 => 0x20240c01c281258000080c0114e00c436000020240c45c03125800008090114d00c626000020240c0107b131800008090103a0f8626000020243c030040f98000080c01109530436000580080d0300400d8000080c010b604c0360000218c0c0100700d800008560300401c036000800243b010070c5800008460303401c4c6000020240c05c1300d80052c090300401c726
  | 6, 1, 15 => 0x20240c2c01302d800008090840c010076000090300400cf20c1800008370340c010036000800240401c03549800008090311101c036000020240c0115100d8000080d0300401c3e60000a0240401c031898000240c01c03124306000020240c010870c9800008090300401d5060008b0640c0103d00d80002809030040e803600002118090307b02d800008090300453c036
  | 6, 2, 0 => 0x340c010030c14000080c03c040f4036000020240c0740700d8000080903155010076000021940c0101300d800008090301f174036000020340c0100329d800008090311b00c49600002030043880310d8000080c0103d00c436000025500d0300400d802024270300400ccb7000020240c0115300d800008090300402ccf600002034230300400d80000837030040f8436
  | 6, 2, 1 => 0x25740c0100732d8000080901c03124626000025700c0d00700d800008090303a00c496000020240c0100756d800000190301701c035000090dc043f0030c180000809030c900d5a6000090101300c620c1800008090300456403600002024670100700d8000080c010c800c436000025600c0101300d800008090300401d576000020240400d561898000084b0300700c496
  | 6, 2, 2 => 0x20240c01007591800008090100700d636000020240c0445c02d800008095880c010036000020240c01091151800008090300448c036000020240c0116102d8000080c01007218436000090ec0401c035818002e0090300401d5f60000203c0401c035798000080901003188f26000020243b010070c580000809030ca32487600002030041ec0310d800008090300702c456
  | 6, 2, 3 => 0x20340c0101300d800008095980c010036000020340c3280400d8000080c00c32124436000800243b01c0312580000809030041743e6000020240c010c802d800008095940c010036000091c00401c030c1800008460303401c0b6000090dc04040030c1800000020340400c625000021180c0d0030c98000080c2280700c436000f40240c0103a0f980000809030040f40b6
  | 6, 2, 4 => 0x21840c010030c9800008090cc0f0100360000903004170030c1800008090116700cf26000580240c04407219800008090308a00c32600002024270300312580000809030041702860000202452040070bd8000080c03c0404c3e6000020300702c4910d80000809030041ec0b6000020300401c2f10d8000080903004218326000090301101c0b0c18000080c010130f8436
  | 6, 2, 5 => 0x20240c0116c00d800008090100700d6b600002030044200310d8000080c0110700c436000020240c010071f1800008090100700d6a6000020040c0103a00d800008090301701c036000021840c0100702d8000080c0100700d69600002024700103a00d8000080d03004044036000020240c2280702d800008091081101c0360000226c0c0100310d800008090300401d686
  | 6, 2, 6 => 0x20240c010910f98001cc09010071c862600002030042d80310d800008090f021030046000730240c0103a1c9800008090300400d6e60008b0640c01007151800008090440702c626000025b40c0100700d8000240c010070a0306000020240c02c3212580000809030040bc326000090300445c030c1800008090300700c796000020240c0443a02d8000240c010c80f8306
  | 6, 2, 7 => 0x25d80401c035d580000809030040a1366000020240c01c871258000080c01007150436000095d00c010030c1800008090301701c7c600002024370300411580000809030045cc03600002024045c803189800008090105c00c626000090301101c035c5800008090300700d706000730240c010075bd8002e0090301101c0b6000020242a030040f9800008090dc1001c0b6
  | 6, 2, 8 => 0x20240401c28189800008360301f01c036000020240c4254c125800008090111700c626000020240c0103a0a18005e4090300401c036000020640c01007151800008090300401d7860004b0300401c030c1800009130100700c436000021a40401c0310d800008090317701c036000020249b0300402d80000809030b001c0b6000020240c00ccf1258000240c46c0400c306
  | 6, 2, 9 => 0x20280c0d00700d800008090300401d7c60000202437030041318000080c0111a00c436000020240c010b602d8020240f0400700c0b7000020240c010075ed8000000203404040035000090100700c620c1800008090dc4a00c49600002024ba0100329d8001180a0303401c036000020257a0100700d800008090cc0c01003600009030040e8030c18000080c07c0700c436
  | 6, 2, 10 => 0x212c0401c03189800008090dc0c13849600002025800100700d800008090300400c2b60000212c0c0103a00d800008090300401d7f600002024370303e125800008095f80401c0360000202469010030c98000089e03c0400c32600002030041700b10d8000080946c0400c626000020240c010075f580002809030041ec03600002118090dc0c02d8000080903004150326
  | 6, 2, 11 => 0x20240c6100702d800008090301f01c0b60008b064370300400d8000080c0112700c4360000c010030c8430c180000809030c800c49600002024040e80318980022c190300401c3e6000020243c0300400d800008090301f00c326000021840c0118300d800008090300401d826000020240c01007605800008091a40401c0b6000022780f0100702d800008090303d00c496
  | 6, 2, 12 => 0x202452040070f9800008090307b00c496000020240c01c036218000080c010070f8436000020242901007131800008360300401c3e6000020340c0100700d8000300401c0b10c306000020240c0100761d800008090303b000076000020240c0101311580000809030040f8ea6000020240c01007619800009850300401c036000020240c0100b461800008090dc0c0400b6
  | 6, 2, 13 => 0x20258a0100700d800008090300400d896000021080401c0310d8000080c0100329c436000020340c0107100d8000080d0300f01003600002024ba030040f9800008090300721849600002024520dc1000d800008460242901c0b6000020dc0c0100310d8000080d0300400c436000020300401c4e10d800008360dc0c010036000090140c0103a00d800024270300400c306
  | 6, 2, 14 => 0x23780c010cb0c9800008090300401d8d6000020258c0300401d8000080400c32188436000020300400ce610d800008610300700c496000020240c01013131800028090303401c036000020240c010d600d800008090301f01c316000800243b0103a00d8000080911c0c010036000020240c0105c21d8000080d0300400c3e600002030042d80362d800008190340c010036
  | 6, 2, 15 => 0x20242701003189800008096440700c496000020240c04c3e125802024080300401d9070000909c0c010031c98000080903004138326000020240c010073a18000080963c0c0100360000a030040d00700d800008090dc55010036000020100702c6210d80000809030040f832600002030040e80b10d8000098e0300401c036000090300402c320c1800008460240c04c0b6
  | 6, 3, 0 => 0x20a40401c0310d8000240c0100721c3060000202442010030c9800008090300400007600058024370301100d800024570dc0c01003600002025941080400d800008090dc0c0100b6000020240d0300402d800008830340c0100360000264c0c0100700d80000809030070bc496000580240c044070f980000809030131384960000a0240c01c0302d800008090300702d926
  | 6, 3, 1 => 0x20240c0100b399800008090400700d986000020240c0100365d80000809031960100360000234c0c010130f980000809030043003e6000020240c0401302d8000080926c0c00c496000020303401c033ed800160091081101c0360008b0640c0101300d800008091080401c0b6000020240c0100b29d8000088503c0401c036000090300400ccf0c18000080903004171956
  | 6, 3, 2 => 0x202437030040c5800008093c470010036000020240c328c90f9800008091481004c036000020240c01c28115800008330340c010036000020240c01c036698000080c0101300c436000020243716804071800008360300404c036000026640c0100700d800008de0340c010036008090300f0440702dc00008090100b0c862600009030044254c0c180000809030ca1c4036
  | 6, 3, 3 => 0x19d0240c0100700d800008090300450c0b6000090dc0c0103e0c18000080c010a600c43600002024290100702d800008090100333c626000020240401c8718980000809030040e88760000202429010030c98000083303c0404c036000020240c2d80312580000809010031899c6000020240401ccd189800008090301b01c0b6000020300f0101300d800008090300700d9b6
  | 6, 3, 4 => 0x731840c010071c9800008090300401da16000460303401c030c18003d00909c0c010036000020240c6800700d800008091a40700c496000022780f01c03125800008090301d01c1c600002024044254c189800008090300401d9f6000730240c228071c9800008370300400c2b6000020340c010030ad8000240c0103d00c306000020240c01c541258000240c0100700d9e6
  | 6, 3, 5 => 0xc01c03124430c18000240c0107b00c306000020240c010071158006a0090300401c036000020240c011a700d800008090a80c010036008090301001c0b641c00009a60dc0c010036000190300401c03695800008090040c010036000020245a01007691800160090301104c036000020240c0101302d8000080968c0401c036000020240c010036898000240c010c800c306
  | 6, 3, 6 => 0x2024270101000d8000080c03c043f8036000020240c1700b125800008096a40c0100360000a024370300400d802024050300401c0b700002024040f403189800008090300440c03600002030043f80310d80000809030042980b6000020840c0100710d800028090300401c3e6000090300401c860c1800008090dc040f8626000020240f0400702d80000809030040540b6
  | 6, 3, 7 => 0x20240c010076b18000084b0300401c866000020240c010071318001cc020340c01003600002025ab0300400d800008090300404c316000020240432003189800008460d00700c626000610300401c030c18000080903017244036000020240c011aa00d8000080c0740700c436000021180c0d03a00d800008091680404c1c600002024370400302d8000240c2280700c306
  | 6, 3, 8 => 0x90300702c490c1800008096bc0c010036000020240c0103a219800008090840c010326000090300401c2f0c1800008de0300732c496000022ac0f0100700d800008090300400dae60000202470010071518000080700c4918843600002024041ec031898000240c010130f8306000090314a01c036b5800008460240c01c0b6000020303a00c4910d8000240c00c32124306
  | 6, 3, 9 => 0x20240c074030c9800008090300401db16000020240c0103e3c98000089e0100700c896000020240c010fe02d80000809030b001c286000020240c2283a00d800008090dc0c00c496000020240d03003125800008096c00c010036000020dc0d0300402d80000809030071384960000201003188f210d80000809030070f8496000020240401c861898000080c0104100c436
  | 6, 3, 10 => 0x20240c010076d58000085a03c0404c036000020240c0740702d8000080d0300400c496000020240c010036d1800008091080700c496000020240c00c4929d800008610100700c6260000903004320036cd80000809030df01c0b60000926c0c010030c1800028090a40401c036000021840c0103a00d80000809011b200c626000020345a0300400d800008092280700c626
  | 6, 3, 11 => 0x20240c0103a0bd8006e40c0100700db86000026dc0c0100732d80000809010130f86260080909c0c03c0400dc00008090300400cea600002024030c849189800008d30340c010036000020240c00ce6125800000020340c0103e5000025600401c036d98001cc091a40401c72600002024770300400d800008090301001c0b600019030110d00700d80022c190300401c036
  | 6, 3, 12 => 0x20300401c036f1800008090300400dbb600002024520400700d800008090300401cee60000a0240c0101300d80000809030046e8036000020240702c491898000080c0100700c436000020240c0110921d8000240c010b600c306000020240401c2f189800008090300e0100360000202437010fc0f9800008090201001c036000020d80c0100700d800008090303a02c496
  | 6, 3, 13 => 0x20249b01003189800008090a40700c496000020240c010bd00d8000240c0100715030600000028090300702d4000240c010071c9bf600002025be0400700d80022c190301701c036000020245a074070718000083303c0401c036000020240402c623c9800008090300401dbd6000580240c0444100d800008090100700c936000020300404c035d580000809030041040b6
  | 6, 3, 14 => 0x20340c010030c1800008097100401dc36000020240c0102d00d800008090dc040403e6000020301701c0310d800009c20300404c036000020242a1680400d800024690100700c30600002025c10100700d8002780f0100700c306000020340c010c900d802118090200c01c0b7000020240c010077018000080d0300400d4c600002024120300400d8000080d0300400ca06
  | 6, 3, 15 => 0x580240c0440700d8020240803c0401c0b70000915c0c0100700d800008090300401c0b6000020240c0100771d800008090840401c1c6000020240c04c03125800008190301701c03600002024371c00400d80000809031c600c49600002024042d803189800008090300401dc56000090301f01c030c1800008091c00401c3e6000020240c0112500d800008096500c010036
  | 6, 4, 0 => 0x2024690103a00d800008090301700c326000022780f0103a00d80000809030a600c4960007302437030041c98000240c0105c02c306000580240c01c032958000080903004724036000020240401c54189800008090dc0c0440b600002024373dc0400d80000809030040e8546001380243b0100700d8000080c01c035c043600002024370300414d8000080c7200700d926
  | 6, 4, 1 => 0x20240c0116c02d800009cc0340c010036000020240c010070c58000080907c0700c6260000272c0c0100700d800008090301f0e8036000020240c7281302d800008090300702d306000020245a01007071800008090301701c0b6000020300f010032f98000080d0300400c726000020300400cbe10d800008090300430003600002030b001c0b10d80000809030041703e6
  | 6, 4, 2 => 0x90300401c3e0c1800008090314f00c496000020240c010031b98003780c0100732c30600002030042d80b10d800008c70240c01c0b6000020cc0c03c0400d800008090300400dd06000020240c011170f9800008090300400dcf60000401c03188430c1800008de0300445ccb6000020240c01007739800008330300400c4360000c0103a00c430c180000809031cd010036
  | 6, 4, 3 => 0x20dc0d030031258000080c0100700c2b6000020240c0117302d800008090105c02c626000020240c2c00b0c980000809031d401c036000020240401d22189800024370300400c306000090340c010030c18000080974c1001c036000020240c7480702d8000240c01007138306000020240c01c0b0918000080903007540496000020240c01c4e745800008090dc0c010286
  | 6, 4, 4 => 0x20240401c037558000080c01007608436000800243b07c0700d800008091c00404c036000020245201c03091800008097300c0108160000012c0c0440700d400008090300401d146000020240c46c040f9800024420100700c306000020240c0100b2f98000240c0100329c306000090640c05c0700d80000809030fe00c496000020242103007125800008650240c01c0b6
  | 6, 4, 5 => 0x903004768030c180000846030341ec036000020103a00c6210d8000080926c04040036000026980c0100700d8000640c0101701c03600009010030c8620c1800008090300401dd96000020240c011d800d8000083c0300400c436000090300400ce60c1800009d70300401c0360000212c0c010070f980000002024370400b50000212c0c0109500d8000080903007758496
  | 6, 4, 6 => 0x212c420100700d80000809030040e84e6000020240401c3e1898001cc090300404c726000020240c0114500d80000809030040e83e6000090100702c620c1800008de0100732c626000020240c0441302d800008090cc0c0100b600009030040e80b0c1800008090dc1b010036000023780c0103a32d802024140300401c037000020240c011db02d8000084b0dc0c010036
  | 6, 4, 7 => 0x730240c010a61c98000080901003188a76000020240c77c0702d800008097780c01007600002024420103a00d8000080c0100700ddd6000090a40401c030c18000080900c49188f26000020240c104031258003d0020340c0100360000a0240c0100700d800008090dc0400c626000020240d010031898000080901007138626000020240c7700702d8000080903004518036
  | 6, 4, 8 => 0x90300404c030c1800200090ec0401c3e60010a0640c0100700d8000080d0300400c32600002024040e80b189800008090300404c286000020240c7900700d800008090300401de36000020243c0300402d800008093fc0c01c0b6000020240c329e200d8000080901003398626000020240c011e1781800008090300438c2f6000091f4370300400d800194190300401c036
  | 6, 4, 9 => 0x809030110401300dc003d00c0103a00c4360000903004298030c18000080d0300400c8160000202427030040f9800008370300402c436000020240501007071800008090ec1f01c03600002024290103a00d800008090dc0c1c40b6000020240c01c031258000080c01c0b10d926000021840c2280700d8000080d0300401c0b600080024370ec0400d8000080c0103e0c8436
  | 6, 4, 10 => 0x26380c0100702d800008090dc0c0108260000211809030070a180000809031ca01c0b6000020240404c03189800008370300400cc2600002030041740310d8000083603004174036000000080d0300400d4000080911c0c0100b6000020240c0100779d8000080903004798036000020243301003071800009e50300401c0360000212c0c0101300d8000240c5280702c306
  | 6, 4, 11 => 0x2025eb0100700d80000809030040f8cf600002024370306800d800008090300401dea6000f40240c0103a02d800008091680401de9600009030043f8030c1800024210300401c306000370340c010030c1800008cc0dc0c010036000020240429803189800008090300700de8600002024043f00329d8000080c2d8031244360015c0240c0440700d800008090301d01ccb6
  | 6, 4, 12 => 0x2024040400329d800008010300401c0360000c010c800c430c1800008090680401c03600002350370300400d800008091c00401c036000020240c0105d02d800200090ec0404c0360008b0640c0109100d8000240c0740700c306000020240c040070a180000809030032f8496000020240c010077b1800008090dc04040036000020240d0101000d800008090dc0c010876
  | 6, 4, 13 => 0x20240c010037b9800008d50300400ca7600002024692280700d800008090301101c0b6000020300f0101302d8000240700c49188306000020a80c0100310d8000080c0109100c43600002025ed0300400d800008090cc0c00c496000090303a00c490c180022c0c0100700c926000020300404c0b10d800008090300401c5360000903004564030c1800008d50dc0c010036
  | 6, 4, 14 => 0x20247005c0700d8000080903004170036000020240c01c0b29580000809030041714c6008460240c01c0b019c00008090300443c03600002024043f803189800008520340c0100360000202421010071898000240400c623c8306000020dc0d01003189800008611a40401c0360000202421030040e98000240c0104100c306000730240c010071c98000080c01007114436
  | 6, 4, 15 => 0x212c0c0104100d800008850240c01c0b6000020240c0a40702d800009580101300c62600073024050300401d80000809030047d03e6000020240c0103d0f980000809031f301c0b6000020241d01c03189800008097c80401c036000020240400c627c58000080903004174316000020240c0743a00d8000240c01007590306000027c00f0100700d80000809031ef00c496
  | 6, 5, 0 => 0x20240c0109102d800008460300702c43600002118370303400d800008090300401c286000020240c010450c9800008090e803124626000020240c010c80f9800008094a00401c036000020300401c4c10d800008460303401c3e6000020243c030031258000240c010c802c3060010c0240c010071c980000809031f6010036000020300404c037d580052c090ec0401c036
  | 6, 5, 1 => 0x20dc0c00c4910d8000080c0100700ca46000026c00c0100310d8000080c01c4e12443600002570090300702d8000080c01c3e124436000020240c0107b0f98002b0090300401c036000020240c0101321d8000080d0300700c496000020240c0112c00d800008090104100c62600080024210ec0401d8000240c0100700c306000022789b03c0400d800008090a80c0100b6
  | 6, 5, 2 => 0x90301701c030c18000080c010077edfa6000020240c0104c0c9800008090308a01c3e60000212c0c0100700d800008090300700df96008090200c0440702dc002000909c0c010036000020340c01003071800008090840c000076000020240c7e00702d800008090dc0c010866000020240c46c0400d800008095d00c010036000020240c01c037dd80000809030ae01c036
  | 6, 5, 3 => 0x9030043203a00d800008090100700c626000020dc0d010fc00d800008090dc047f8036000020240c7f40700d80002809030041b4036000020300400cea10d800008610dc0c01003600002025fc0300400d800008091540401c1c6000020240c2c05c02d800008460240c02c326000020244201007219800008610300401c3e600002024370308a00d8000080c0400702c436
  | 6, 5, 4 => 0x202437030040bd800008ba0300400c43600002024190600400d800008098040401c036000025740c01007641800008090304e0c8496000021481001c0310d800008090dc0400c24600002024370100324180000809030048000b60000c010b600c430c1800008090303e0c849600002118290d00700d8000084f0300401c036000020240c010077fd800008090dc8f010036
  | 6, 5, 5 => 0x20240c0114c809800008460303404c036000020dc0d0101000d8000080926c0c0103e6000020241701c03189800008090301002c326000090300400cbe0c180000809030170e8036000f40240c0e8031258000240c2c00702c3060008b0640c010030c9800008090200401c1c600002024290107b00d8000247d0300401c03600002024370300b125800008095080401c036
  | 6, 5, 6 => 0x202452040030c9800008090300402cea6000020240c8280400d8000080c010030c843600002026090300400d800008090300702e086002070240c01c03419800008360300400c326000800243b0100700d800008090305d00c496000020240c8180702d800008090300404ce9600009030040e80381580000a040300401ccb6000020240c0100780d80022c190300401c0b6
  | 6, 5, 7 => 0x20240c011ba02d8000080c0100702c436000020240401c0383580000809030048303e600002024080400702d8000080d030040d0036000020d80c0100702d8000080c0100771c436000020301300c4910d8000080d030b0010036000020240c0100782d800008042d803188436000090cc0c010030c1800008090307101c0b6
  | 7, 0, 0 => 0x2025c40300401c037000020240c010030c8cf700002214090300401c03700002024520100700c627000020240c0a40401c0370000202452030040e803700080008090300401c0b7000020240c7cc0401c037000020240c0100700e0e70008b0080c0100700c437000020240c0100700dbf700080008090300400c327000020240c0100700ca57000000080909c0c01003600002030044240700c437000020240c0100702c627
  | 7, 0, 1 => 0x80008090300401c31700073008090300401c3e70020f008090300401c03700002024330300404c037000020240c0110901c0b70008b008090300400c327000020240c0100700c54700002570090300401c03700002378090300404c037000020240c0110900c327000090300401c03070307000020300401cfc00c43700000008090300402c326000021180c0100700c4370008b008190300401c037000020dc0d0300401c037
  | 7, 0, 2 => 0x20240c0103a00c1c700002278090300700c4970000000809030044254c600002118090300400c327000020640c0100700ccb7000020240401c03188f27000020303b0100700c43700002030040400700c437000020240c0100700d2070008b008090300401c0b7000020240c01c3a00c49700000008090300400ccf6000020240c7e00401c03700073008090dc0c010037000020300401c0332c43700000008090300401c876
  | 7, 0, 3 => 0x20240c0100732c0b70000234c090300401c3e70008b024190300401c03700002024370300400c497000020240c0105c00c0b7000020240c0100713849700058008090301101c037000020240c0100332c327000020240c010070f849700002024371680c010037000020240c8400401c037000020245a0300401c3e7000020240c010073f00b700002118090300401c0b7000020240401c03070627000020240c0100700d3d7
  | 7, 0, 4 => 0x20240c0ec0401c0b700213008090300401c037000020240c0100700c43700002024360300401c037000020240c0101001c0b70000000809030040f403600002440090300401c037000020240c0ec0400c3270000234c090dc0c01003700009030040d00700c307000025d80c0100700c437000020240c0101000c327000020240c8480401c03700000008090dc0c0103e600009030b00100700c307000020240c0100700e117
  | 7, 0, 5 => 0x20240c010073243e700002024520101001c037000020240c0100700d607000020240c0100700c3e700002024190300401c037000020240c010075303e7000090300401c0302c307000023780c0100700ccb7000020240c0100700db87000020240c0100702c287000020240c0107101c037000000080903004320036000020240c03c0401c03700000008460303401c036000020240c0100700e087000020240c8180401c037
  | 7, 0, 6 => 0x2024370300400c30700002024040d00700c62700000008090300401c86600002024b00100700c627000020240c01c03124627000020240c010340e8037000020240c010070f8307000022ac090300401c037000020240c2c0040e8037000000080c01c031244360000000809030041ec03600002024370300432403700002024370300400d4c7000020240c0100713803700073008090300404c037000020240c0100700e147
  | 7, 0, 7 => 0x2858090300401c037000580240c0101101c0370000000809030030c8496000020240c0101300c49700809030040400700ccb8000020240c0100700e157000020240401c0302c627000020240c0103a00c0b7000020245a0300404c03700000008610300401c03600080008090300700c49700000008090308a01c03600002030042d80700c437000730080903004298037000020240c01003188f2700002304090300401c037
  | 7, 0, 8 => 0x285c09030040e8037000090300401c3a00c307000020243b0100700c1c700002028090300401c037000020240c4240700c4970012f008090300401c03700002378090300401c037000020240401c031892e700002024370300400c72700000008090300702c496000020240c0100700d52700000008090300401c2f60000234c090300404c037000020240c010071c83e700046028090300401c03700000008090300404c3e6
  | 7, 0, 9 => 0x20243c0300401c037000580080c0100700c43700073008091680c0100770000000809030042d8036000020240c01cfc00c497000020240c0101300c30700002118090300700c497000020240c010070f8f87000020240c32804324037000020240c0100700e1970009e0240c0100700c307000000080926c0c0100360008b008090300700c49700218008090300401c03700002025cc0dc0c01003700002024330300401c037
  | 7, 0, 10 => 0x20240c0ec0700c497000020dc0c0100700c437000020240c0400700c497000c3008090300401c03700000008091a40401c036000000089e03c0401c03600002278090100700c6270000227809030040e803700002870090300401c037000020245a0301d01c037000020240c01c0332c49700000008090300401c546000020245a03c0401c037000020240401c3a00c627000020240c0121b01c037000020261a0300401c037
  | 7, 0, 11 => 0x2025c20300401c037000090300401c0318830700073008090300401c03700002024210300401c03700058008090300401c0b7000020240c8740401c0370008b008091c00401c037000020240c0100700dfa7000000300401c0310c30600058008090300400c327000020240c0100700d75700000008090301f01c036000f4008090dc0c010037000020240c0101300c72700002024520300401c2f7000f4008090300401c3e7
  | 7, 0, 12 => 0x80c0103a00c43600002024370300400c81700002024d20300401c037000020240c0100702d957000000240c010030c8306000020245a0300401c037000020240c0122001c0370010c008090300401c0370021f008090300401c03700002024370300401c0b7000020240c0100700cfb7000800240c0100700c30700002024370300400c32700002878090300401c0370000000809030041700b6000020240c010070f8327
  | 7, 0, 13 => 0x20300401c1300c4370008000809030040e803700002030ca0100700c43700000008090dc0c01003600000008090340c01003600073008090300401c72700000008090300401c4e60000234c090300401c03700009030044240700c30700000008090300401c3e6000000240c0100702c30600000008de0300401ccb6000020240c0103a00c627000020240c0100700c497000000080401c03188436000f9008090300401c3e7
  | 7, 0, 14 => 0x90300401cfc00c3070000000809030040e80b6000460240c0100700c307001b90240c0100700c3070000000809010030c862600000008090300400ce66000020240c01c03125307008090300f0100700c0b800000008091080401c03600000008090300400ca7600002500090300401c3e7000f4008090300404c037000020300f0100704c037000020240c0100700d0670008b0240c0100700c30700080008090100700c627
  | 7, 0, 15 => 0x90300401c0332c307000020240c3280401c0b70008b008090100700c6270008b00809030040e8037000020240459c0700c62700002574090300401c03700009030043200700c307000020240c4380401c037000020240c010e101c037000020240c3280400c327000020240c0100700c30700002024044240700c627000020240c011090e80370000231c090300700c49700000008090100702c62600002030040440700c437
  | 7, 1, 0 => 0x2024520dc0c010037000020240401cfc00c627000020240c88c0401c037000090300401d2100c307000020240c8880401c03700002118090100700c62700002024520300401c3e7000020240c0101100c3270000211809030040e803700221008090300401c037000090303b0100700c307000020240c7200401c03700009030040400700c307000020242a0300401c037000020240c0100704c0b700000008090a40401c036
  | 7, 1, 1 => 0x20240c2c00700c0b700002024df0100700c627000020240c0100700c927000020240401c0332c62700002025cc0300401c03700058008090300700c497000b8008090300401c037000020240c0103a00ccb7000020240c5040401c3e7000020240c0122401c037000020240c010070f8457000020240c46c04040037000020240c0100700c727000020240c0101101c0b700000008090300404c036000020240c0100700cd17
  | 7, 1, 2 => 0x80008090ec0401c037000020240c0112901c037000020300401c0310d3d7000020240c0100700cf87000090640c0101101c03700002024370300700c497000020240c011e201c037000020243b0100700c62700002026260300401c03700002024040400700c627000020240c0ec040e803700002894090300401c037000020240c010100e803700002024050300401c03700207008090300700c497000000080903004298036
  | 7, 1, 3 => 0x2026290300401c03700002026280300401c0370000000809030043f8036000020240c0100700d907000020240c010070f93f700000008090840c01007600000008370340c010036000020240c0100700cea7000020240c0100700d9870000289c090300401c037000020244b0300401c03700002024370300400c1c7000000240c01c03124306000020240c0100700db67000020240c010070703e7000020240c0100700dd17
  | 7, 1, 4 => 0x20640c03c0401c037000000080901c031246260022c008090300401c0370013e008090300401c03700000008090303a00c496000020300401c030f8437000020640c0100700c437000020244a0300700c4970022b008090300401c037000020240c0113c01c037000020300f0100700c437000020262a0300401c037000f4008090300401c03700000008090301d01c03600002024520300404c037000027c0090300401c037
  | 7, 1, 5 => 0x20240c0100700dad7000020240c0100702c437000020240401d3500c6270000202437030040d0037000020240c03c0400c3270000202437030b0010037000020240c0103401c3e7000020240c2c00401c3e7000020240c010030c8437000020240c0100700cc67000020240c01c1300c497000020240c3280700c497000000080901003188f26000020240c0100700da47000000080903004104036000020240c8b40401c037
  | 7, 1, 6 => 0x8090300401c036000020240c010077ec037000020240c0440700c497000020240401c03188907000020240c0100702c3e700002024190300401c0b7000020243b0101001c037000020240c010c001c037000020240c0100700d347000020240c010030ca147000f9008090300401c037000020240c0101300c1c7000020240c03c0401c0b7000020240c010030f832700002024190300400c327000020240c0100700c817
  | 7, 1, 7 => 0x138008090300401c037000580084b0300401c037000090dc0c0100700c307000020240c0123001c03700000008090301701c036000020240c010030ca157000020240c0100700df5700002500090300401c03700002560090100700c62700002024520301001c037000020240c5280401c0370022f008090300401c037000023780c0100700c437000580240c0100700c30700002024370300400c0b7000020240c8b80401c037
  | 7, 1, 8 => 0x8090640c0ec0401c038000020240c010030ca1970000202437030040e803700000008090300400cbe60000000809030b001c0b6000020240c010070e83e7000020240c0103404c037000020240c2c00404c03700002378090300401c0b7000020300401c0310d8b700058008090100700c627000000080c010b600c4360005800809030040e803700002378090300400c32700002024550300401c0370000211809030041ec037
  | 7, 1, 9 => 0x20300401c0310dfa7000020240c5040401c037000000240401c03188306000020240c0100700c45700000008090cc0c010036000000240c0103a00c306000020245a0300401c1c7000020300401c0310d75700002278090dc0c01003700002025be0300401c03700002278090300401c3e7000020240c0123101c037000020240c0101300c0b700002024520300401c03700002024370100700c62700002024080300401c037
  | 7, 1, 10 => 0x20243709c0c01003700000008090103a00c62600002118090300700c0b700000008090f00c0100360008b008090300401c547000020240c01c03124437000020240c0100700c4c700232008090300401c037000021180c0103401c037000020240c011e101c3e700002024e50dc0c010037000090300401c1300c30700002118090303401c03700080008090301f01c03700009030ca0100700c307000730080c0100700c437
  | 7, 1, 11 => 0x2024610300401c0370000234c0c0100700c437000020240c010070f9c37000020240c328040e803700073008090300401c0b7000000080c010070f8436000020240c01c4e00c497000000080d0300401c036000020240c01c030f849700002024190300700c497000020300401c0312443700073008090300400c32700009030040440700c307000020240c0100700c1c7000021680c0100700c437000020240c03c0700c497
  | 7, 1, 12 => 0x2025d30300401c037000020240c010030c8497000020240c010110e803700080008090dc0c010037000020245a0300400c32700080008090300401c3e700002278090300404c037000020240c0400700c0b7000028cc090300401c037000020240c0108a01c03700002024370300400c627000020240c010070f862700000008370300400c436000020240401c1300c627000020240c0100700d3f700002024ca0100700c627
  | 7, 1, 13 => 0x20240c0103401c037000020240c2c00401c037000020240c0110901c3e700000008090dc0c0100b600002378090300700c4970000234c090300401c0b7000020300401c0310c3070000234c090300400c327000020240c0100702c497000020240c010071c81c700002024370101001c0370000000809030040f8326000020300401cc900c437000020300401c03530437000020245a0300401c0b700002024040440700c627
  | 7, 1, 14 => 0x20240c8d00401c037000000080c0101300c436000020240c010030c8307000020240c010073240b7000020240c0100700c0b7000020240c0100702d4c7000020240c0105c01c03700000008090300417403600002031c80100700c4370008b008090dc0c010037000020240c0100700c89700002024d80300401c0370008b008090300401c3e7000090300401c030c1207000003d009030040e8036000020243703004424037
  | 7, 1, 15 => 0x20240c0100700d5a7000020240c0100700d2e700002574090300401c0b7000022780903c0401c0370000202437030043f0037000020240c0100702c307000026dc090300401c03700002118090dc0c010037000000080c03c0404c036000020240c0101300c627000020240c010073f03e70000227809030043f803700236008090300401c037000020240c8d40401c03700002118090300401c3e7000020300401c031c8437
  | 7, 2, 0 => 0x90300f0100700c307000020240c0101f01c037000020240c010031c8327000020240c0ec0401c3e7000020240c0101001c3e7000020240c0100700c317000090300401c0310c307000020240c3280401c877000020240c0123801c037000020240c0123704c03700002024370300400ccb7000020245a0100700c1c70000285c090300401c037000020240c0100732c3e700058008090300401c86700080008090300404c037
  | 7, 2, 1 => 0x20240c3280442403700000008090a80c0100360000000809030042440360000242c090300401c037000090300401c030f8307000020240c1c00401c037000090640c0100700c307000020240c010071c80b700000008090300404c0b6000090300401c030c1b87000020240c46c0401c03700002024370303b010037000020240c0123901c037000020243703004040037000000240c010c800c306000020240c6100401c037
  | 7, 2, 2 => 0x20240c0100700de9700002378090300401ccb7000f40080c0100700c437000020240c03c040e8037000020240401c03188437000020240c0103a00c4370014b008090300401c037000020240c0100700d7170008b008090300404c037000020240c0100700cec700073008090300700c497000020240c3dc0401c037000b8008090300401c0b700002118090a40401c03700000008090300401c456000020240c0110904c037
  | 7, 2, 3 => 0x2024e50300401c037000020240c010030c8ea7000020240c0100700e02700002378090300445c0370013e0080c0100700c43700000008460240c01c0b6000020240c0100700d927000020245a0300700c497000020240401c030f862700002024190100700c62700000008090300401c4c6000020240c0103a00c3e70000202419030040e803700002118090300404c037000020240f0100700c62700002278090300401c037
  | 7, 2, 4 => 0x2024270300401c037000020240c01c03125067000020240c0ec0404c037000020240c0101004c037000f4008090300400c327000020240c0100700c067000020240c011e101c037000020240c0100702d90700000008090dc0c00c4960000000809030071384960000234c090300700c497000020300401c030c84370000000809030070f8496000de0240c0100700c307000020240c0101300ccb7000db008090dc0c010037
  | 7, 2, 5 => 0x2378090100700c627000000080c0100700c436000020300401dfb00c4370000237809030040e8037000020240c0100700d5f700000008360300401c036000020240c01cc900c497000020240c01c03530497000020240c06c0401c03700000008090300400cea60023a008090300401c037000020240c0100700da5700000008090301001c0b60000022c190300401c036008090300f0101101c038000f4008090300401c0b7
  | 7, 2, 6 => 0x2024210303b010077000020240c0100700c6a70023b008090300401c03700000008090300400c326000020240c0100700ccf7000020240c01c03124e07000020240c0123701c03700080008090300401c03700000008092e80c010036000020240c0100702c327000020240c3840700c497000020240c01c03124307000020240c0100700c6270012f008090100700c627000020240c0100700dc3700000008091481001c036
  | 7, 2, 7 => 0x20240c0443401c0370008b008090300401c03700058008090dc0c010037000020240c0116701c037000020245a0300401ccb700058008090300401c3e7000020240c0110901c037000730240c0100700c307000020243b03c0401c03700000160090301101c036000020240f0101001c03700000008090300401c0b6000020240c01c031c8497000800240c0ec0401c03700000008090301300c496000028f0090300401c037
  | 7, 2, 8 => 0x20240c0100700e3d7000093480c0100700c30700002024370340c010037000020240c0440700c0b70000000809030ca32403600002118090300401c037000091680c0100700c30700000008090300401c316000026e4090300401c03700002024370300401c3e700000008091680401c1c6000021480c0100700c437000020240c0100700d33700058008091080401c03700000008d30300404c036000000080903004300036
  | 7, 2, 9 => 0x202419030040f4037000020240c37c0401c037000020240c0100700ccb700000024370300400c306000020240c0123e01c037000d30240c0100700c307000020240c010c801c037000000240c010070f830600002024370300400ca7700073008090100700c62700002550090dc0c010037000090300401c031243070008b008090301701c0370007300809030040e8037000730240c0100700c727000020240c01c03125d17
  | 7, 2, 10 => 0x90300401cc900c307000090300401c03530307000020240c0103a00c497000020240c01007484037000020240c0100700c287000020245a0100700c627000f4008090300700c497000020245a030040e803700002024520300401c0b7000020240c0ec0401c03700002024080300401c0b7000020240c0101001c03700002900090300401c037000020240c0101d01c03700002024520300400c3270023f008090300401c037
  | 7, 2, 11 => 0x20240c0100704c3e7000020240c3280401c3e700002025760300401c037000020240c010071c8cb7000020240c01c030c849700000028090300401c03600000008090dc0400c6260000234c090100700c6270000234c09030040e80370000000809010070f8626000020240c9040401c03700058008090300404c0370000000809030040e83e6000020240c0100700e057000020300401c03070437000020240401c03124627
  | 7, 2, 12 => 0x20240401c03188307000020240c0101101c3e7000020240c0103a00c307000db008090300401c037000090300401c031c8307000020240c010070700b7000000240c0101300c306000090300401c030c0d17000020249b0300401c037000020240401cc900c627000020240401c03530627000020240c0100307032700002908090300401c03700002024370300404c0370000202437030ca010037000020240c01c03124c67
  | 7, 2, 13 => 0x20340c010035000020240c010b600c437000020240c7280404c037000020240c0100700e437000020240c0100700d307000020240c0101701c037000020240c010b601c03700002030040d00700c437000020240c010c000c1c700002030b00100700c437000020240c0100700d5e700000008090300400cf26000020242a030040e8037000020249b0300f01003700002024370300404403700000008090300700c496
  | 7, 2, 14 => 0x20240c0100700c907000020240c23c0401c037000020240c011fe01c037000020240c0100700d6f700000008090dc043f00360000231c090300401c037000020240c012240e8037000020300401c0302c437000090300401c030c1b37000020240401c031c862700000008090101300c626000020240c0103a00c72700002025c40300401c3e7000020240c010074d4037000020640c0103401c037000020240c0100700e447
  | 7, 2, 15 => 0xf40240c0100700c3070010a008090300401c03700000008090dc0404003600002560090300401c037000020240c0103401c0b7000020240c2c00401c0b7000020243c0303b010037000020240c0124501c03700002194090300401c037000580080903004104037000020240c0103400c327000020240c3280404c037000020240c2c00400c327000800080903004174037000020240c7480401c037000020240c0100700c247
  | 7, 3, 0 => 0x20240c77c0401c037000090300401c030c8307000001cc090300401c72600002026470300401c037000020240c0100700c87700058008090300401c03700000008090301101c0b6000020240401c03189b67000020240c011dc01c03700002810090300401c037000020240c0101104c037000020240c0105c01c0b700000008091c00401c03600002024520300700c497000020240c0100302c327000020240c0124601c037
  | 7, 3, 1 => 0x20240c010070f8437000022780c0100700c437000090300401c030c1ad700002024370300401c037000020240d0300401c037000020240c010070f9e0700073008090308a01c037000020240c0110900d4c700002024ff0300401c037000f4008090100700c62700002026490300401c037000f400809030040e8037000020240c0124801c03700000008090300417003600207008090300401c037000020300401c3a00c437
  | 7, 3, 2 => 0x20240c2600401c03700002024190300401c3e7000000240c0100700c306000020240c01c030704970000202437030041c403700002024370300f010037000020300401c0310d92700000008090300401c286000020240c0100700ca7700000008090300445c036000020240c03c0401c3e700002550090300401c03700002024370300400c437000020240c1a40401c037000022780c03c0401c03700073008610300401c037
  | 7, 3, 3 => 0x20244a0300401c037000020240c010c800c307000020240401c03189347000020240c7280401c03700002278090300401c0b7000000084b0300401c036000020240c0441001c03700002278090300400c32700000008090311b0100360008b0080903004244037000020240c010070e80b7000090314a0100700c30700002024760300401c037000020240401c030c862700002024370300400c3e700002024190dc0c010037
  | 7, 3, 4 => 0x20240c03c0404c03700213008090300404c037000020240c0101300c437000800080c0100700c437000020240c0d00700c49700080008360300401c037000020240c2c00700c497000020240c0100702c06700002378090dc0c010037000020240c3280401c03700002378090300401c3e7000020300401c03188437000020240c0100700c86700000008090100700c626000020240c8b8040e80370000000809030040e8036
  | 7, 3, 5 => 0x292c090300401c037000020240c0100702d5f7000020240c010030c8627000020240c0100700ce77000020240c9280401c037000020240c01c0302c497000020240c0100700c2f7000020240c0101101c037000000080c010030c8436000020240c0101300c3e700002024190300404c03700000200090ec0401c036000020240c1080401c03700073008091a40401c037000091480c0100700c30700002118090300401c4c7
  | 7, 3, 6 => 0x80c0100702c436
  | 8, 0, 0 => 0x8090300401c031c9c00008090300404c036008090300401c030c1c020240c01007324037008090300401c03531c00008090dc0c010036008d30240c0100700dc00008090300401c3e6008090300401c03125c020245a0300401c0371cc020240c0100700dc02378090300401c037008090300401c030f9c02024190300401c037008090300f0100700dc020240c0100700c437
  | 8, 0, 1 => 0x809030044240700dc00008090300401c0b6000020240c010030c9880008090300401c037008090300401c03189c000080c0100700c4360089e0240c0100700dc020240c010070e8037008090300401c0302dc020240c0103401c03700809030b00100700dc020240c0100700c1c7008091480c0100700dc00008090300401c036008090300401c030c9cf4008090300401c037
  | 8, 0, 2 => 0x20240c0101101c037008090300401c1300dc020240c3280401c037000020240401c0318980000809030040e8036000090300401c030c1802024370300401c037160020240c0100700dc00008090300700c496008090303b0100700dc020240c0101001c037008090300401c0332dc020240c010073f0037008460240c0100700dc8b008090300401c037
  | 9, 0, 0 => 0x8090300401c036
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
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
  | 0, 0 => 0xf0e7671cf880000000000d81cff0680000038003e1e07cff1ccc0686dbb6ffffffe0000000000007fe0000000000006cdb
  | 0, 1 => 0x7fe0000000001fc73fc0000007ffcc0003fc01ff80fc000000001b36ffc03e0000000ff00007fffc0003fc01ffecff
  | 0, 2 => 0xe000f8781f000000001ffff00000000671fc038003e1ff8000000000671cc0003fc00000000e000f80000000000001e000fc
  | 0, 3 => 0xe000f878003f38003e0000000000000781b3fc0330001b00d800cc007ec03f0000001ff8000ff0000000000003fc01ff80fc
  | 0, 4 => 0xffe70000000000001e000fc00000006dbb6ffffffe1fff0300000000000038003e1e070001cff0686dbb6c000001e07000
  | 0, 5 => 0xcc0006db36c000001e0700000fce706c036003ff9c000000ffffff80033fc03ff9dff80fc0000007fe03f3ffffffff9324
  | 0, 6 => 0xffe77ffcffbfc0001ff80001fff07f81f3ff800001e07c0000ff007ffcff3fc3c62638c1d1ccc0686c0360000001ffffff
  | 0, 7 => 0x1f0fe0e0fc38b8ccfe5e49124000000000000003ff9d9c73e200ff00000000003c39c000000e333f906dbb6c033001ff80fc
  | 0, 8 => 0xffe77fffffffc03e1ffffffe000f878040900000019f730000ffff80003fc03fc01e000fc00f0e7601c388003c639c731d
  | 0, 9 => 0xff0000001b0007ffc1e1fefdbffffffffe4c907000001b6edbff0000781f0007ffc1fff83fc1fff0787e0c0003c39dfff3fe
  | 0, 10 => 0xe0ffff0000003fc0001e000001cff06ffe03f073301a1b6e001ccc0686d8b6b83ffe1fffcff0000ffffe000ff333fbfb1224
  | 0, 11 => 0xffffffffc0003fc1fffffff00f0e7670038003c39d9c7ffbffffff801fffc73fc1bffeeffe000f87800003ffffffe07cff
  | 0, 12 => 0x78003f38003e01f8300ff00f87fffc007c03e01f83ffff00007fffc03fc03fe007f03ff000006db803ffc0639c0ce1
  | 0, 13 => 0x1b3fffc03fe000c030000e00000003fc03ffff80fc0000007fffc007ffffe1f83ff00ff0006c03638003e1e070fe
  | 0, 14 => 0xffe706d8b6b83ffe0000000033301013b76ffc03fe007f03ffffff86dbb6c73301a0000000000e0781c3f803fc01ff8000
  | 0, 15 => 0x7f1cc0070cfe41b6e241cffe78000000000000006c000000e0671cf8873301a1b6edb1fff0787e0ffc03fc00006cdb
  | 1, 0 => 0xc006061bb6c73301a006cdbff00007fffff00000001b6200e000f87fffffc0330181b6edb00cc0606d8b6bffffffff80fc
  | 1, 1 => 0xff006700383fc00000000ff0000007ffc000000000006cdbffffffffffc038003e0006cdbffffff801ffff83ffe01ffc03
  | 1, 2 => 0xe0ff07f81f0038003e1e07cff000000601c00073301be49124ffffff801fc0c03ffffffffff00f0e7671cc038003e0007c03
  | 1, 3 => 0xff00001fc0ffffc01fffffc1c3306f93b89f8f0c7878e2c600f0e77ffcf887c001fe003fcffff00001fff003c001fc00fc
  | 1, 4 => 0xff0018800300403c39c1862c21fff07ffffffc03fffe1f83ff00ff00671cc00000381e07cff1ccc06fffff6c0000001b6200
  | 1, 5 => 0xf0e718e30778003e0006c0000f0e7671ffefff33fa000000ffff007fe03f073301a1b6200fffffffffcc038f33e41b11d8
  | 1, 6 => 0xffffff800000003ffff9c73ffff0018801fc0c03ff9de070fee3cc06f92476c000381fff3fe0000007ff8803f333fbfb7eff
  | 1, 7 => 0xe000f8781f3fffffffe638cff00f0e7000000000cc01ff80241fff0787e0c03fffc63ff8cfdff000006c0003fffffe006cdb
  | 1, 8 => 0xffff07ffffc007c00001f8300e000f8781f3fc03c39d9f73e2fffffff81f00003ff9c0000feffccfeffffffc03f39d9f73fa
  | 1, 9 => 0xff0f18800000073fc1e1b6edb1c000686db80ffc0001fff3001c000006db80383c3fdfc7fff0000e0601c38803c39dffffff
  | 1, 10 => 0xe00000781f3fc03c39d9f7ffbff0018ffffc07800001ffff00fff0e77ffff8803fc01ffffff0000007fe03f3fc03fe007c03
  | 1, 11 => 0xff00fff81ffffff301bffffdbff0f1898e3003fc3c62038c01fffffffffcff80000000000d81ccc0687fbf6f800001fffc00
  | 1, 12 => 0x33f90000093fc3c63ffffffe0ffff7fffffc03ff9d9f73fa00fce767dffec03f39f9c73fb1fffe7e7fcf8803c01c1c0300
  | 1, 13 => 0xc000061b36c7ffc1e1b6edb00fffff9247ff8fffffe491ff00ff007fe03fffc0000638c00000000061bb6c030018006cdb
  | 1, 14 => 0xf0007fe0383fc0060638c1d00ffe77ffc3fbffffff9c73e200ff00000000000039c00730200ffe77ffcf8803fc019f00f8
  | 1, 15 => 0xe000f87fff3fc03c0019c73e000f0ffe71cf8c03c0019c00e000ff078000003fc3c6263801cfffffff9244938ccfe4000000
  | 2, 0 => 0xf0ff671cffc7ffc1e00000000ff07ffe03f003f39c00000000f0e77ffff8b8003e1e07cfcff0f1898030740000019f7300
  | 2, 1 => 0xffff80003ff8303f9f87effe000f8781b3fffffffe1b6e00ffff007fffc03ffffffff80001cfce7e7dffec03fffe000000
  | 2, 2 => 0xc006671cf08000001fc7300e333f9792009073fc1a1feedb00ff06ffe03fffffc62000000e300f8793f7ffff301bffff00
  | 2, 3 => 0xf0e778003f3fc03ffe4ff2700ff007fe47f003c39dfc7fff00f0e77f1cff803ffff9c73e200ffff800036ffc3c62638004
  | 2, 4 => 0xffe7671cff803f39d9c73e200f0e77ffcff80000019c730000f3e77f3cf9870001a006edb1ccc06ffffffc0000001b6edb
  | 2, 5 => 0xffffff801fc0ffc03fe000000e333f97fe4c9003c39d9c73e21fcf0686fbb6ffc0001fb7e00e00000781f3f003fc000000d8
  | 2, 6 => 0x1cc00606dbb6c03c39d9c1320ffccff86dff6c70001a006e03e300f9000440003ffffffffff00ff067ffcff803fc001f8000
  | 2, 7 => 0xe300007924403fffffe0000ff00ffff8000000000000000000ff001898e3077ffffe0000000e000f8781ffffffffffe000fc
  | 2, 8 => 0xffe77ff8bf8000001ffffff0000007fffc038c03e5e07dff00f0e7671cfe803fc01ff80fce333f9793f7fffccfe5ffff24
  | 2, 9 => 0xffe767fcf8803c39c0000e20000e7601cf880300181862c2ffffff86c03638003e1ffffffff00007fe30000000019c0000
  | 2, 10 => 0x1ccc0686dbb6c03039c1873c21ccc0686dbb6fffff9dfffffe00f0e7671ff8ffc03ffffffff00cc0067dcf607f301a1fefdb
  | 2, 11 => 0x3fe000003ff00007ffff6ffc03e1e07cffe3fffff9244907c3c0203800000f0e77f1fffffc03ffffff03
  | 2, 12 => 0xfff0ffe71ff8c03f39dfff3fa00ffe07ffcff80000001b6edbff00ff801fffc03c39dff8000000000671cf08000000007f03
  | 2, 13 => 0xe333f97fffffffc3c62030c19ff00007ffb80003c39c006cdbff00ff801fc03fc03fe1fff0300ffff801ffff8ccfe5e491ff
  | 2, 14 => 0xe000f8601f3ec03ffffff80ff00ff0000003f003ff9dffffff000000671ff6c03c39c00730200000007e0c000003e0006cff
  | 2, 15 => 0xff3ff9f9e449003fc01e000001ccc06861bb6c73301a1b6ed81ccc0686dbb0803fc01ff80e0ffff06800000073301a006c00
  | 3, 0 => 0xe333f978040938c03e5e49124ff00007fff003f333fbe07cff000000061880073fc1a1b6eff1ccc0686dbbfc03fc01ff80d8
  | 3, 1 => 0xf0e7671cf8bfc0001ffff001fcc0786dbf6c73301a1b6edb00f0e7000038803fc01ff80fcff000000030007ffc1e1b0200
  | 3, 2 => 0xff0c0098e306403f39dff73fe000000001830803ff9dfc73feff00007fffc900003e00000ff00ff077fe0ff0000000006c00
  | 3, 3 => 0xff33fff924c90000001ffffffffffff80000000000000073001fff0787ffc0c7ffc1fff9324ff00007fffc0c7c001e000300
  | 3, 4 => 0xf0e7671cffc700001ffff0000000000003fffccfffe4ff2700ff007ec03f3fc0000000000e300f879244938003e1e4fdff
  | 3, 5 => 0xcc067ffcf6bfc0062000000000000781f3fc73301a1b7fdb00ffe77ffcc0003c39dfcf3e600f0e70000003ffc3fc000000
  | 3, 6 => 0xffcc0686dbb6ffc0000007f001c000686dbb6ffc0063ffffff000000671cf8800039d9c73021c0000001b36c03fffffff3ff
  | 3, 7 => 0x792449383ffe1e07cff00cc0006c036003fffe0000fcff00007fffc0003c39d9c7fe2ff00007fffffc000001ffff00
  | 3, 8 => 0xcc06801b36c03c39c1c03001ccc0686c00038fffe5ff91fc0033007920090700001ffee0000f0007fe03f073301a1b6cdb
  | 3, 9 => 0xff0f0018e307380c3e5e4112400f0e7671cf8873ff9fffffffff00007fffc038003e1fc7fff00f0e767fcf8b83ffffe07cff
  | 3, 10 => 0xff00007f1fc0073f01e1f6fdbff00f8001fc0f8003e00000d8e0fff87fe03f3f003e1fb7eff1ccc0686c0803fc0c62608c05
  | 3, 11 => 0xfcccfe80000038fffe5e4912400ffff80003ff8003e18070e200f0e700183080000019c73e21c000006db80003ff9f9c73e2
  | 3, 12 => 0xe333f9793fc9c03cffd9c73e6ff000067dfc038003e1e07cdb1ccc068000360000381807cfbe3f3ff7f3cf9800c385841120
  | 3, 13 => 0xf007671cc03fc3c62000c1dffff007fe33f380cfe1e4902400ff007fe0ff00000001b6cdb00000006c00007ffc1e1f8000
  | 3, 14 => 0x1cff0687e080003c39dfc73e2000f18800007400c3859c73201ccc06fedbbfc03fc01fc00fc0000e70000003fffc00000000
  | 3, 15 => 0xcc00001b36c03f0019f00f8e000f8781f38803ff9dfff3fc1cffff86dbbfc03301a0000dbffffff87e4c03f333fa1b6edb
  | 4, 0 => 0xffffff87e0c038333e1fb7cff00000018e3077ff301a0000001ccc0006dbb6f8c0c6060800400ff0006c0003fc3c6263ecdf
  | 4, 1 => 0xfffffffedfbfc7330001b6ed8ff00ff801b80c03c39d841120e333f9792440003c39c000000ffff18ffe03f00ccc04048100
  | 4, 2 => 0xfff0e77fffc03fc0381ffffe2000f0018e0073800060600c1dffffffe71cc03f3f3ffff7fff1ccc068618b0b83c3fd9c73e2
  | 4, 3 => 0xffffffffffff3ff3001ffffd8e000007f1fc03ff0019ffffc21cfc06e7dbbec03fc19ffe2fe1c0c0080c3067ffffff9c00e0
  | 4, 4 => 0xfff0e7000000073301bffeedbffff06ffffffc73f39e1b6edbe0f0e77f1ff8bf3301bfb7edbffffffe01c38b800000000000
  | 4, 5 => 0xfffffffffff6f83c3fde07cfffc00007edf803ffffff9f7ffbffffff8618b0bfc00019c7300e0ff007fff3f3f3fffbfffeff
  | 4, 6 => 0x1ccc06e7dff6ffffffffffcffe0f0ff000000383c3e1fc7cfffff0007ffff83ffffffffffe2e00000781f36c73f39e000000
  | 4, 7 => 0xffffffffffffc7000019f7f001c00000000003ffffe1ffffffffffffff1ffffffffffffeeff1cfce7e71cf8873339b9b7efb
  | 4, 8 => 0xffe07ffc3fb800381e07ce200000078000000330000000001cc00606dbb0bffc3fdffffff0000000000003fff39ffffffb
  | 4, 9 => 0xfff0e7671cf88033001ff80d81cff007ffbbf073c39d9f7fe2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x45f0e7671cf88011000a924d8beff7ed5b2adfa157ebe97cff3ccc2eaedbb6fffffff56dbb7d7aa857ffdd22a155ebe96cff
  | 0, 1 => 0x92aa007fe912317d755fd77fcd7aa857ffdd224bfd41ffa4fc28442aaa5b36fffffff56dbb7ffaa857fffd22ebfdebffecff
  | 0, 2 => 0xe855fafa5f3fffeaa15ffff486da0856f5fd23ebffebfffcff45a085671cd035fff5556d3b4e855fad0162de015541e924fc
  | 0, 3 => 0xe855fafa5f3ffffffff56dbb7a8557afa5b3fc433000bb24d890dd507ec93f24bfd41ffa4fcffaa8555b6c035fff55fff7fc
  | 0, 4 => 0xd7fff755b4edaa155ebe96cff3ccc2eaedbb6dfeaabe16db03d7aa8555b4c03a157ebe97cffbeff7efffbbff5eaa15fff748
  | 0, 5 => 0x38cc2aaedb36f000201e9744855fce76fddfebffffff56dbb728557a80022df5fffddfff7fe92ff507fe93f35eef55569324
  | 0, 6 => 0xd7fff77ffdffbfeaa15ffff4817aa052fe9d23a00201e97c48d7ffd57ffdff2e83c62638c1d3ccc2eaedbb6c000000a92448
  | 0, 7 => 0x525ae262bc38b0ccf4544912445a0854514c035fffdddef3f692ff5055a02d117c39d1453a2c333d17b6d5b24bfd41ffa4fc
  | 0, 8 => 0xfffffffffffffffffffffffffc011d050040935eaa15fff74800557a80002de4bfd41ffa4fc45f0e7671cf891696779c7355
  | 0, 9 => 0xffaa857fffd20ffb8bebfefdb57aa8505a4c00f330babb6edbffaa857fffd225ffd55ffa7fc17aa0505a0c035fffddfff7fe
  | 0, 10 => 0xffffffd5b6edffeaa15ffff48beff7efffbbfcf330babb6edb3ccc2eaedbb6febffebfffcff92aa2affe912f526751521224
  | 0, 11 => 0x557aaa493fc000000a9244845f0e7671cf89b7d3bfbd7ffb28557a80022defbfdfbffeeffe855fafa5f3ffffffffffffff
  | 0, 12 => 0x92ff507fe93f3a157eb4058b7ffffffffffffc5ffdfe1683b7ffffd57fffff1b402be005b03ffaa857fffd20a3c1239c28e1
  | 0, 13 => 0x28557aaa5b3fca000aa00080345f0e74514e89b402bea97f4bd7aa857ffdd205ffdfe1683b792ff507fe93f3a157ebe97cff
  | 0, 14 => 0xd7fff77ffdffbebffeb56d8b72b662bab7b76ca000aa000803ffffffffffffcf330ba124a93c055f27a5d3fa4bfd41ffa4fc
  | 0, 15 => 0xd7aa857ffdd20f26550bb6e6cffffffd5b6edca110aaa96cdb45f0e7671cf8bffbabfffffdb17aa0505a0c02ebfdebffecff
  | 1, 0 => 0x2cc42eae5bb6cf330babb6edbffffd57fffff35eaa15fff748ffffffffffffcf330babb6edb14cc262ed9b6bffffffffffff
  | 1, 1 => 0x92ff5077a83d3feaa1556db00d7aa857ffdd21b792bfbd7fdbfffffffffffffa157ebe97cff6d55ff8016eddeaaaaa16d803
  | 1, 2 => 0xe800807a5f123ffffffffffff45a085671cd00f330ba124a936d00af8016c0c0155eaa924ff45f0e7671cf89a002aa005803
  | 1, 3 => 0x92ff5055a02d3ffff55fffffcae337ed13289e1b0cd8d8e2c6d7fae77ffdfaa155555e927fc6d55d50016ed203d541fd24fc
  | 1, 4 => 0x280008800200517c39d9c73e217aa052fe9d200155ea0000b7d7ffd577bcfd3a157ebe97cffffeeaffffff6c522010bb6648
  | 1, 5 => 0x45f0e74d55eaba157ebe97cffedf5ffff5ffffffffff56dbb7ffffd57fffff0f330babb6edbffffffffffffd473204bb35d8
  | 1, 6 => 0xba5f7a90a22dd17d7ff9c73f728000880020075fffddfff7fec366abd12464f5fffddfff7fed7aa857ffdd23f377fbfb7eff
  | 1, 7 => 0xfafffaffff3fee97dea638cbf6df4efc516ece4aed41ffa46c17aa0505a0c02ebfd63ffacfdffaa857fffd23ffffffffffff
  | 1, 8 => 0xffaa857fffd205ea814168300e855fafa5f3fd57e39dbf77eaffffffffffffc0155c80000b6ffffffffffffd57f39dbf77fa
  | 1, 9 => 0xba0f1890a2054f330babb6edb3c882eaedb92ffeaa15ffff483c88042edb923b7d7fffd7fff4050e2621c38917c39dbd77ea
  | 1, 10 => 0xe855fafa5f3fd17c39dbd77eaffaa8dffffd27feaa15ffff48fffae77ffffaa4bfd41ffa4fc0000002a49121b402be005b03
  | 1, 11 => 0xed55fffa5ffffffbabfffffdbba0f1898e3074e82822028801ffffffffffffca110aaa96cdb3ccc2eaedbb6feaaa01fffc48
  | 1, 12 => 0x11500000092e83c62ebac5dfffffffffffff5fffddfff7fe7dfcefefdffed17d3bf9c73f357fae767bcf88168014140300
  | 1, 13 => 0x28c42aae5b36cffb8bebfefdb00557a80002df0ddfef4491b792ff507fe93f2e82800638c082cc42eae5bb6cb310bab96edb
  | 1, 14 => 0x92fa407fe93a2e83c62638c1dd7fff77ffdffbffffffdefbf7baff7ad5b22dd14029c005302d7fff77ffdffa4bfd41ffa4fc
  | 1, 15 => 0xfafffaffff3fd17c3159c73e045f0efe71cf8c03c1019c20e00000000000002e83c62638c1dffffffd5b6edf0ccf45449124
  | 2, 0 => 0x45f5ffe71cfdc5ea81416830092ff507fe93f157f39d1653b245f0e76f5dfaba157ebe97cffba0f1898e307556a215bf7748
  | 2, 1 => 0x45f5ffc514edfb357fbf97effe855fafa5f3ffffffffffffffffffd57fffff3ffffffffffff7dfcefefdffed17d7ff1453b7
  | 2, 2 => 0x45e0a7671cf0b168215fd7748c333d15124490fbb8babfeedb92ff7affe93feebfd635688b5eb77fbfb7f7ffffbabfffffdb
  | 2, 3 => 0xc5f5f77f5dff9b402be005b0392ff507fe93f3b7d7fffd7fffc5f5f77f5dff917d7ff9c73f700557a80002de482c40428004
  | 2, 4 => 0x45f5f7671cfd957f39d9e73f245f0e76f5dfab5eaa15def340c7f3f7773cf98b110baa96edb3ccc2eaedbb6c000000a92448
  | 2, 5 => 0xffffffd5b6eddb402be005b03c333d15124491b7d3bf9c7bf33ece2eaefbb6ffeaa15ffff48e855d07a5f3f24bfd41ffa4fc
  | 2, 6 => 0x3ccc2eaedbb6d16c3151413207dccafaedff6cb000ba004a03410081000440117d7ffbd77ffd7fff77ffdff84aa800168000
  | 2, 7 => 0xc322815124403ffffff56dbb700557a80002de0155414000b42800088843027ffffff56dbb7e855fafa5f3ffffffffffffff
  | 2, 8 => 0xd7fff77ffdff9168215bd774845a0856f5dd23a557efe97dff45f4e76f5dfeaebfdebffecffeb77fbfb7f7fffeef55ffff6c
  | 2, 9 => 0x57fae767bcf8917c39d1453a24550e7621cf881300989862c2fffffffffffffa157ebe97cffbaaa007feb1211682159c7340
  | 2, 10 => 0x3ccc2eaedbb6d17029c9873c2bcdd7efedbbffffffddfffffe45f0e7671cf89b402bea97f4b55ec856fddf60ffb8bebfefdb
  | 2, 11 => 0x28442a801224c0000aa000003ffeeaffffff6fffffffffffffc333d1512449048280002800045f0e76f5dfabfeaabfffff4b
  | 2, 12 => 0x6df0efe71ef8f5ffb9dfff7fad7fff77ffdff8a110aaa96cdb6d00af8016c0f5feb9dfff7ea45e0a7671cf08000000000000
  | 2, 13 => 0xc333d17b6d5b2e83c62638c1dffaa857fffd21b7d3bfbd7ffb6d00af8016c0db402be005b0300557a80002df0ccf45449124
  | 2, 14 => 0xe855fafa5f3fe4bfdebffa4ff00555000002d35fffddfff7fe6de4afef5ff6d17c39d1453a20000000000000a155eaa96cff
  | 2, 15 => 0xd33bd151a44924bfd41ffa4fc3ccc2eaedbb6cf330babb6edb3ccc2eaedbb6e4bfd41ffa4fcffffffd5b6edcf330babb6edb
  | 3, 0 => 0xc333d15124491040204001100ffaa857fffd23f377fbfb7eff45a085671cd00f375fabb6eff3ccc2eaedbb6e4bfd41ffa4fc
  | 3, 1 => 0xd7fae777bcf8bffbabfffffdb3dcc2faedbf6efbb8bbffeedb005062000028a4bfd41ffa4fc28000000020005ea814168300
  | 3, 2 => 0xba0e0898e306757f7ddff77fe004022221830b5fffddfff7feffaa857fffd200155ea0000b797ff557fe9ff0a00000a96c48
  | 3, 3 => 0xc733d55124c90000000a92448ffffffd5b6edd14021400530017aa0505a0c005ea814168300ffaa857fffd20140014000300
  | 3, 4 => 0x45f0e7671cf8bfeaa15ffff480000000000003bccfff44db2792ff507fe93f2e82800428800c333d15124493a157ebe97cff
  | 3, 5 => 0xd7eea77ffdf68a000220008010000002a49120f330babb6edbd7fff77ffdff917c39d9c73e2d7fae755b4e8bffffff56dbb7
  | 3, 6 => 0xffeeaffffff6db40214005b002c002eaa5b92ca00022a92c49000000220810116829d9c73423ccc2eaedbb6f5ffffffff7ff
  | 3, 7 => 0x3ebffebfffcff38cc2aaedb36c0155ea0000b7ba0a003aeb121b7c39dbd7feaffaa857fffd20000000a92448
  | 3, 8 => 0x28442aaa5b36d17c39d1453a23ccc2eaedbb6f4fff45ffb5fc8233505120092faa811ffee4892ff507fe93f0f330babb6edb
  | 3, 9 => 0xba0f1018e307304c745441124c5f5f7771cfdbffffffffffffffaa857fffd23b7d7fffd7fff45f0e7671cf8ba157ebe97cff
  | 3, 10 => 0xffaa857fffd20f7b0bebf6fdb6d00af8016c0fa157ebe97cfffafffaffff3fff377fbfb7eff1488040480802a80c62408805
  | 3, 11 => 0xfcddfed496adf4fff455691b400557a80002dfa157ebc878f745f0e7671cf891682159c73403ccc2eaedbb6d17c39d9c73e2
  | 3, 12 => 0xc333d1512449117c7dd9c73e6ffaa857fffd23a157ebe97cff3ccc2eaedbb6da153aba97cfbc7f3f7773cf9904c305041120
  | 3, 13 => 0x45a085671cd00a01462000815baff507feb3f308cf4144902492ff507fe93f0e330aabb6cdb1088002ec91205ea814168300
  | 3, 14 => 0x16aa0405a080317c39dfd77ea000518800005516c3159c7360bcdd7efedbbfe4bfd41ffa4fc4500a70014c0bffff5556dbb4
  | 3, 15 => 0x38cc2aaedb36c43f101bf24f8e855fafa5f3ff5fffddfff7fe3cdd7eaedbbfc0110aa00009357aa8505a4c03f377fbfb7eff
  | 4, 0 => 0xffffffd5b6edfe377ebfb7cff0000000841023ffbabf56db933ccc2eaedbb6e080c4040800492ff507fe93f2e93ceaebecdf
  | 4, 1 => 0xffffffffffffcf33010bb6ed86d00af8016c0d17c39d1453a2c333d1512449317d7dd5453b6baff58ffeb3f40c8804048100
  | 4, 2 => 0xfffae77ffffabffeb9dffffea920f1018e1072a01462610c1dfffffff7befdff7f7ffff7fff3ccc2ea69ab4fb7d7ffdc7bf7
  | 4, 3 => 0xfffffffffffffffba15ffffd8eda0857f5fd23ffaa9dffffca3cfc6eefdbbee5bfdd9ffe6fe380c0888c3067ffffffdefbf7
  | 4, 4 => 0xfffae755b6e8afbb8bbffeedbffffffffffffdf7f3bfbf7ffbedf0e77f5ffabf332bbfb7edbfffffff7befdfa00201405800
  | 4, 5 => 0xfffffffffffffb7d7fffd7ffffc88847edf923fffffffffffffffffff7befdffeaa15defb40faffd07fff3f3fbfffbfffeff
  | 4, 6 => 0x7decafefdff6fffffffffffffedf5ffd516edfa3d7ebfd7cfffffac57ffffa3ffffffffffffe844aafa5f36df7f3bf165bb3
  | 4, 7 => 0xffffffffffffdf6a215bf7f483c88040492803fffffffffffffffffffffffffffffffffffff7dfcefe79efcdf373bbbb7efb
  | 4, 8 => 0xd2fff27ffd3fba14389e97cea8000007a491204330001200903cc8262edbb2bffffffffffff92aa0055a0003fffbbffffffb
  | 4, 9 => 0xfffae777bef8a4bb801ffa4d8beff547ffbbf1f7e39dbf7fea
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 588 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 588 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 588 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 588 then wireAt i else 0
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
  | 5 => 1
  | 6 => 125
  | 7 => 73
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x488b615c
  | 6, 0 => 0x8ce6acb388620e107f3bfced7d8a11e37ced81b67baeb68b7953bfa7783a65af767b7133730ae2ca71ae6c226e0a654a6d55df3e6b0e643e69904ec96961d5b461d2dd3a5caf2cd35ac80da459e1e4e458814a3c56e3c45a547ca7b2547454f751b439c450042a014df67c844da559464a33b8c749aef55f486c406145f76560444fe8774389e2583e15c9fb3a4ffc3c38132deb338dc01b310d147d2ad2ef2123a8da9420d3d9321f45679b1ec9a2f71acafc521a5d57271795125816a36f1715e9c52315b5cecc15359cfd138fa7f910dcc7690eccb7400d8687440a5bbb060a4b7ec00a22b85e099f121f095030e108c0717605a617bc00deecc100cc74db
  | 6, 1 => 0xfba0428cfb9a71fefad3ffe0f6ddde78f65e2a99f582bca8f322257ff2f600f9f2469f4aee27f9cdecdb2a90ea77d118ea0c083be800842de6deae5ee59a4bdce0b0c46fded432d1de3480bcdc0a71e8db2c04c2d9a8cf76d96a2915d897976bd847802cd5d1e85ed3ca8f6fd148d45acf6ae6fbce12a4a5cb0bb8d7ca5ff633c6fd925ec67bd8d5c59fd2d1c5867703c0eb8503c060a091bd15572dbafd75fcb85c1fffb749d50ab2a179deb258d772aee36e06aeb1faadae129a99a89a1b07a85cec60a77709d8a3a81e18a074b5ca9f8f7a7d9e626cf09bb3769b97b4d8af9508b3e092d67fed92c61ebb92c42ceb902d5b0c
  | 7, 0 => 0xee9b0dd6ec58a0dbe4386609e399ff01e006d2d7dc5b1b28da5e734ed702273cd0e21cd5d07dc621c629c73fc0a94172c09467eaba2b822db275c1e6adf473f8ab7128a0a8845e94a837e8f9a50f6f2da4fa95a5a0e187959839f57d967edfc892a935379244de83924276378f3934cb868acfaf8547b5508130b34b7adb1b246bbf6b7e6874221a6650e12d62a89ff75db7a25f563a36374c9baf514c86d5c94b36c4a049c137dd470ecdb244efaef6448b58424488eff63e22f7d83b8c25f93661bf253092a0e22cf45da32955dcb128f185fd21da3c201c91f0b51972832318bc18ae159b56a60e62c7b30d31a827064069db0626d8910346c6ec002f4827
  | 7, 1 => 0xff33d146fd1304b1fbadfa39fba0a51cf9554771f303c3f4f29bf981efb5a3deeee8ad45
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 6, 1 => 0x0
  | 6, 2 => 0x0
  | 6, 3 => 0x0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 39 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 39 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_320 : ∀ i, 320 ≤ i → i < 330 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 330 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320)))))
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
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1406 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 1392 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1406 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688)))))) (range_split (range_split (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split z6_832 (range_split z6_848 z6_864)))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))))) (range_split (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split z6_1184 (range_split z6_1200 z6_1216)))) (range_split (range_split (range_split z6_1232 z6_1248) (range_split z6_1264 (range_split z6_1280 z6_1296))) (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split z6_1360 (range_split z6_1376 z6_1392)))))))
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
private theorem z7_864 : ∀ i, 864 ≤ i → i < 865 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 864 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 865 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))))))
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

def target (x : Fin 6 → Bool) : Bool := (18441379146845126656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_100593__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_100593__k11_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282223755339957429536733890032435200 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340183401488096247183847342066200739840 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18441379146845126656 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 9) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_100593__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_100593__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 7 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 9
    ⟨fun i => (29 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (29 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_100593__k11_aux
theorem PEqualNP.Outside.V_meta_100593__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282223755339957429536733890032435200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282223755339957429536733890032435200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_100593__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_100593__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
