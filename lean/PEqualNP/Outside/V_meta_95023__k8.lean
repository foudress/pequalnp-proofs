import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

/- Gate elimination, input relabeling and table search adapted from odinfree, open-goat/pequalnp-proofs PR 73804. Apache License 2.0. -/

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.V_meta_95023__k8_aux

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

end PEqualNP.Outside.V_meta_95023__k8_aux

namespace PEqualNP.Outside.V_meta_95023__k8_aux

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

end PEqualNP.Outside.V_meta_95023__k8_aux

namespace PEqualNP.Outside.V_meta_95023__k8_aux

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

end PEqualNP.Outside.V_meta_95023__k8_aux

namespace PEqualNP.Outside.V_meta_95023__k8_aux.PermInputs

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

end PEqualNP.Outside.V_meta_95023__k8_aux.PermInputs

namespace PEqualNP.Outside.V_meta_95023__k8_aux.TableSearch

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

end PEqualNP.Outside.V_meta_95023__k8_aux.TableSearch

namespace PEqualNP.Outside.V_meta_95023__k8_aux.BaseCert
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (5431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
0x11a2000000d000033c670cd19832c650c91900006380018c314620c3184304600bf0000005f0bd1782ec5d0b9000000000000000005c0000002dc000000000005b00016a2d000000000000598000000000000000000000000000000000000000000000016400000000000000000001622c0578ae15a2b055800000000550a915000053800000000000a6000000000000000000000014a290518a21422800000000027c00000000278000000000004e89c00026c4d0000002644c09712c2544a0931240004880012023c4708d11822c000000002284488810e21842800108000418821022003f87e0001f40007c0f61e83c8000001e0000000001dc000000ec0003a8740e6000390000e21c0000000000000006f0001b8000000da000360000d6000000000d41a4340670cc000328000c818c310610000000006000017c2f0000001742e05b0b41640005800015c2b0550a8000298000a41442804f0001382684c096128248000900002384608a110000430001082084007e0000003e07a0f01d83a0000e41c03706c000000000000d4000340660c8188000000c000000000000178000000000000005c0000002d0580ac150000520a013826000094120230440001082003e0780000003a0700d800000068000000000640c01702c0000a814026048000000000000880002003c0700d01802c0500901001c0300500800c01001,
0x12de000b716d0005b0b596a0005a4001682ce598001652c858c000002c4584b015f2bc574ae15b000568001592b055cab0002aa00000000000000001542a654800000000000a88002a053ca70000000000014d00000000000298000a580029400000149290000a3800000000a31452880000000000050c00000284000000002825009f93e0000000013d2780009d8000000009d1390004e0000000004dc9b135268000000002664c8001310000000013025e0009700025a0009612b2544a49400000049c93125248000000000000000000000048c0000024448400000000000000000000009000023e0000000023c4740000023846c8d000000000000000000008c80023045c0011622a000000000004500000000044c8911100000000000000000000000000000000022043c8710d0000008610b21442484000000000838000000008300020a000000000000000000020840c8110100000000000000000800000003fc7f00000000000000000000000fd0003f000000000000000001f60007d0f91f000000000000000000001ee3d87a8f40003cc00000000000790001e23c0778ee00000000000000000000ed0003b000000000000000000003ac750e91d039c000e6000000000e5000000720001c600000000000000710001c23806f800000000000000000006f0dd1b836c6d0d91b035c6b0001aa0006a0d300034800000,
0x13e0000f79ee000000001ed0007b0000000007ac000000007a8f49e83ce798f28003c878cf1000000784001e03be000001de000000001dd3b8000000003b6768ec9d83ae758ea9d400074ce9000000000e8800000000e8000000000001cf0000000000039c000e6800000000e61cb000728e49c838e718000000000000000038a0000000000000000000000000001c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c33847040000000000000000380000df9be0006f400000000000000000006f00000000000000000000000000003766e8dc80000000000000000000001b836e000db0000000000000036a000da1b30006c800000000000000000006c4d81af0006b8000000006b4d60003566a8001a900000000000000000001a834e000d30000000000000034a000d21a3344684001a033e678ce99c000000cd99a000664cc19732c000ca800000000000000000000019432600000192322000c800031e638c680031862cc5189000000c418700000000000000000c318530800000000000000000003060000018200000000000302600bf800000000000000005f80000000000000000000000be97c0005ec0017a000000001792f000000000000000000002ee00000000000000000000005d8ba9742e65c8b8970,
0x1568acd59000000ac400000000ac157aae00000156800000001562ab554aa400000550a9c002a654a00152000000a8d51000000000002a1000a814fa9e000a754e0000000000029b534a6400000000000000000000000000000000000000000a614ba9600000000295000a5000293000a4948a9000000147a8e51aa3145a8a00000000000512a20000000000014380050c00142800508a0c0028200000140a804fe9f80027d0000000027c4f69e8002794f09dd3b2754e89cd392714e09bc000000009b936a6c4d69a934a6800099d332654c898d312614c00012fa5e4ba0012e25b4b4000000004b20012c0000000012b800000958000000000012aa5400094d292514a093d2724d0000000024c00092c0000049400000000000001248000009200000000091c0024600000122a4400090d212414808fd1f23d0000011e23b4740011c8000008e00000046e0011b0000008d51a0004668c918a3045e8b9168000008b115a2a4520011422744c00112a244460011122144087d0f21d43886d0d21943085d0b00042a851098004248450800000083d0720d41882c00000414001048000000010420740c0000000040a811018000000010100000000000000000805001ff000000000000007f8fe800000000001fc3f67e8000000007e40000000000000000000000000000007e0001f7000000fb1f50007d0000000007ccf91f1,
0x16a2d41a7b4e69ad30000000000000000000000000000696001a5349690001a3b46000d140000000000000000000001a2343684d05a033f67ccf59e33b674ce59c33766c0019ab34666cc99880000000000000000cc197b2e65acb195b2a652ca193b2664ac9191b2200000000000000c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc340030c616c2984b0860e0000030660ac1181800000c0980b005fe000002fe5fabf17d800000be97caf800000000000000000002f7000000000000000017b000000000000000000017a800000000000005e800000000000000000005e6000000000000017900000000000000000bc400000000000000005e000000000000000002ef000000000000000017700000000000000000bb400000000000000005d8bad752e9000000002e800000000000000000002e700000000000000001732e5000000002e45c6b8970ae0000b7c000005bcb740000000000000000000b716dada000000002d90000016c2d75ac000002d500000000000000000002d400000000000000b4c00000000b480000000000000000000b44002d000000167ace59a000002cc00000165800000001652c900000000000000b216380000000163000000b15622c30000016100000000000000000b05602bf0000015f0000000015eabc000aed5d000572ae15b800000ad80000056a00000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e11c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c13817000000000000000000000000dfc000000000000000000000000000000df9be800000000000000000000037c6f6001bd3796f0000000000000000037700000000000000000003766eadd1b98006e4dc5b836f6dcdb4000006d8dadb53696d0d9c000006ccd94003646c6d88003616c0d7daf35d6b80000035b6b4d65ac000000d5dab3556a8d4c000000000000000000000000352,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0x159b2ed61cb556e281c39b160feed828a3572ef578bb75dcec575e285bf88d743143b1895749ab6220197cb4843b89d751ad627c798483a5fadf13a9af62bd498506e60387d716215c786d7061d5c38ad72800f0ee2158cb018e290019a200e27d559a968e69da29a56896cccdaa670c6bd8a9ad6266ad88baa5c8eb1731b160feed828a3572ec575e285bf88d743143b00197cf1e61389574b4843a0e97ef5261589d7537c4ea1b980e2b5cb87570e1b5c188571e1f5c4003c38a070e01cd28d0346d8659ab514800c4faab352d20d3b46b666715438535ec54d6b13356c45d52e475cb9cd8b07f76c1451ab9762baf142dfc46ba18a1d800cbe78f309c4aba5a421d074bf7a930ac4eba9be2750dcc0715ae5c3ab870dae0c42b8f0fae2001e1c502a670c01cd38d734ad88d1b61968ae85200313eaacd4b49b666755538435ec54d6b13356c45d52e4362c1fddb05146ae5d8aebc50b7f11ae8628760032f9e3cc2712ae96908741d2fdea4c2b13aea6f89d437301c56b970eae1c36b8310ae3c3eb8800787140a995438500e6a46c1a76c6695b11a36c32d15d0a400627d55db333cab0059af62aacd8b1ad626ac58a1ab622abd893aa5c86c583ab5611eed828a3572ec575e285bf88d743143b00197cf1e61389574b4843a0e97ef5261589d7537c4ea1b980e2b5cb87570e1b5c188571e1f5c4003c38a054caa155384,
0x1ba16c8d5ba8008434121076a842dab1096ab080f580800000ce5d1721e8400420f74c835d2a0b7480150230e184cb48432b208ca4803251f6c7475cae5593356e4cb5b53256b4c55a52f5638075f443d7dd3474684d7e71f622ea9c8bc9740f1dcfbc573cf05ce3b9730002d91ab142e9c0210b05c41daa1096ab0a0fc00800000ce590d63f45c870075f443d7d800e3cc918780441483107ba6008424189076a90b0ff00800000ce590d63c42d8dd1721a01d7d10f5f60038f32861e0110520d74a806178340100008300400672c86b1d216c6884b18a2e43003afa21ebec0071e654c3c0220b7480210892641e4950692441648c00212a68e8c018a1558295b14af17e27d558a371cea9c88005516c8d2ba2006285560a56c32bc5f09f55628dc73aa722001535b2346e857be2871a001e4ba05ed8a1c680078ee7d7ae2871a001e2b9e5e98a1c6800784e7579e2871a001e0b9c5e58a1c680077ce6d78e2871a001deb9a5e18a1c6800774e6577e2871a001dcb985dd8a1c680076ee5d76e2871a001da3965d98a1c6800764e5575e2871a001d8b945cf8a1c680075ce4d7362871a001d63925c98a1c6800754e45847bb7180015ab9060feedc6000362e3d837bb71800051b8e5f1eedc6000c50e3585f87710003ddb8c609e1dc40004fee2d81f87710000bdb8a605e1dc40000dee24039a91e469c729a51ac68c6acc1,
0x154e9f4cd59c758de0d35b4560d146737d3616e55c3913877356bb612153356e273761e1dc417b7149fdc5bac724f25d03c573cec5ca000566dd9ca1ad142d0d96b0e62ac46583b60041ad308716bd1f44386f712001bc86c4f05d5da8020d698438b5d8fa21837b89000de4362762e6ed00106b4e21c5adc801221bdc48006f89c8365852deecc0106b4c21c5ae47d10a1bdc48006f21b13a1717642ccb8006928a80b7b5b0e000835a622f2cfcbbb3a2eacd8b9b34b02588bdb8a0dee27c3b88000e41393790d89d5d8a5f0e0cc23d87d2dc018bcb3e2eece4bab352e6cccb8b31f0ee20bdb8a000dd939bb0755658c5d812c8001bb3116f29f03627975eeaacb18ab0258c00376622de53e06c4eeeb8052796829dda027f717e1dc40004f89e93a2722f2eb45e97800c5d5af1736ba5ddafc985505c5ae16f6b61c00106b4c41b52ed812cd5f8b0a7c0149eccca793309dccba7532c9ccca97b7141bdc4a7f716001bb3946c0d0d96b446f3671d62a392e2d8380022dc01835a6a2f2cf8bbb392eacd4b9b332e2cc6c19680dee24bdb8af0ee20003926f61b139bab00c5d4401730fe5ddaf9796c11e92f9716b85bdad8700049ecb286b4c49ccc42753125edc506f712001bb3116f29f036597b00ea8e3b60212ac1b2ccc5bcf25d0000ba06b452ba938acb083aae6c93316f0a4006285d389f556f25d00a371cea9c8800,
0x161a6b58997961fc798486f7125edc53bd734eb9c99b171eeb1c9000ea6f04052796709dd9ba7566c9f58827b61c1c5b5a73760ddc634af55a291dc9ae00e6a5de9a77786b5899ab623c79849a577627d571a318f2c5dd27f717e1dc43ac7246c5c7baa722003a997578000836a7a0d69be4109a90224c38b6b6f83765a2ba6fe3865babe148ee4d7007352ef4d3bbc35ac4cd5b11e3cc24d2bbb13eab8d18c7962ee837b89758e48d8b8f764e55d8b94001d4cb9bbf0041ad4106d4c921c4fc7c108de4678716d6e08754ba58a291dc9ae00e6a5de9a77786b5899ab623c79849a577627d571a318f2c5dd06f712eb1c91b171eeddcb800ea65bddf003142b3452aba9803ca5a8d8146e39deb9a762e500009e352ef4018a15862955d4ba1cb2d46b8a371ceddcbbb17280004f1a777800c50ab714aad65a0d696434051b8e762e51d7393000278d2bbb0062855b89f5552d06acaf17c688039af772295589a919469c649a51906b5899ab623c79848a371cec5ca3aa7226c5c7bac724003a9cb177402d59b5155ad3955b4d552d3153b4b562c5157b12e3cc255ab90f76e30007531486bddc805276dc8a1b2b282c9c9fb2427ac88a2aff001d4b8f21120e9191fbb801291caca452b090caba412ac8fcaa800490cb6b43b74be1c19ec7b1025d80317576a5cdda16f7665c5d9179685610b9a7a0149d5d8a7975e9ddd706d,
0x117123455c7d10b1ec3f34943f1302435548916032b614b31903c34541f1201f3424120f190c470724e8029436564fd9214164e4f5911ad78c6c5c7bac725e1dc406f713d4de09457860011f971796d4452aba56402e5a8dd55ed3d56b4e556d3554b4c54ed2fddb8c762e515ab90000ac1be1af794d4452acf56402e608f655ed3d56b4e556d3554b4c54ed2cd73c86ec975ca2a6712a4dbca66f76e31deb9a56ae40001ac8f92324cab0b215fec006d79267d878c355cd90d5007346d8657aad14800cd4bbd34eef0d2bbb142b744faaf54e692d91a3ba0726da9a6564d4cd8b8f754e4451b8e792e81d6392f0ee20001ac6f0e55bb9ae790a98360020e2a05ca9c90d6969c09b7564d4dbb3c5b7a6d4d7b50ba2719a6a2c8a014db0a598c81e1a1209078c8623839274014a1b2b27ec90a0b2727ac8a3d87e90a2764c0b80dee27c3b88f76e30a2bc3ea6f040023f2e2ac5e3803142b0c4fabf9743a65c8e314ada9a6a2c8a014da7233078c8629858274014a1b2b27ec90a0b2727ac8851b8e76ee5dda39628af0fa9bc10008fcd6bc66a6accd11af6a16c8d0f87711eedc6000686dd958bc5601d4de0800492f117ff53782000a2bc35fdd4de0800076f080106b5201b53648d1571f84597000c5d5e017377e5bddf3881ecdec6a0716d730167cb356a291dc9ae00e6a5de9a7778695dd89f55c68c63cb17746ad88977,
0x178ee7ddbb97f0ee20a2bc3ea6f040023f2ec6b84f2a6b66f558ba0a010024e7a1177083db7a0d6d905008106008435bf90b6f8425bb2135f843d7db10197c7d889aa00e6a4609a71806945f9a317d2c1574ae5544e8029436564fd9214164e4f5911ad78dd4de09b171eeb1c93aa722515e180048c8fcd709f7a867d878c355cd90d5007346d8657aad14800cd4bbd34eef0d2bbb362e3dd5391146e38001ac35ca9ad98a013cf4c031756bc5cdae96f6b65edc50002e05d9392764f05e038bd26d01c1a1f877100001ea7d2f2f45d6a7b6849d59fa7367c5e1a9753783e1dc4000358ac13e3d06a45e44ba7d2e920137d844e0df0d7db87996ccd137779cd250fc4c0900f19093a00a50d9593f6485059393d6446b5e3171796ac9a9f53783e1dc41457860011f97635ca995806b79e0293a95b4e65693eb434f6d08bc0064f25753b95c0e2980ba8802e61fcb787dafc96e3d25a4fee2fc3b882f6e28001702ec1adbbbce75a9d4b7a732dc9eda1787710000bca7cb08f34d6b141b2ab9b24b4574290018a174e6a8039a977a69dde1a574468dd089f556aa4d63b172828dc71b171eea9c88003586b9535b8b64f30039a977a69dde1a57766add41a374227d57aa7349744e45b33456d4d32b26a66bde539554adf5383774b4de5d906a0041b5e48716b89d4cb5812cd5f8b0d91305614ba59d3349f1a92b178e5e441c98,
0x12408448c20b22d4acfbd2f3f7488f300400000cf1000010c999131b00c84a0f3db00e68c639ab6d32c5588a4006285ecb1a3d00218ba0a010845dc20f6de835b641f03a4180210d6fe42dbe1096ec84d7e10f5f7c7d869a977a69dde1a57765d9eb89f7a86bdec1ad78c4e8029436565059393f6484f5911b171eeb1c90a371dd4de09457860012323f7b401cd58e73463565dac396aadcd8b8f76ee5dd8b940006b0d71a434c6a18d8a17b2974360026ee31835a700e2dae57aadafc586c2974148d453e3d056402dbe3ca562d4157b4f55ad3955b4d552d3153b4b69287e260486848241e32188e0e49d005286cac9fb24282c9c9eb2235af1837b89754e47ddb8c56ae40a2bc3ea6f040023f35ef6158cb018e290019a200e2855c1ab6956e0d5aa67ac6a5de9a7778695dd89f7a86b5e33ac72428dc71b171eec5ca7bb7180012323f2ec6b9eb8020e2f4836a5d4f26453b9902f2f46bf161b326493e3d00d6f3d39bb0562685bb9a3b66f55aea548c01c9a1209078c8623839274014a1b2b27ec90a0b2727ac88d6bc62e2f2d593530dee27c3b8828af0fa9bc10008fcbb1ae13ca99eb0020e2f4836aa24f26453b9904e663cbcbd1b34652cc9924f8f41c99c45626e2e7adbb7eb1035bce140f4dbb1a26ba9523007269c8ce298586bc9581e3218c61d89d005286cac9fb24282c9c9eb2235af18b8bcb564d4c37b89,
0x142243d0690da2c731870c295caa84f00341ef9450adc96836a661086287559620300800001be68600d60c015826030833e321af9105be000ebe909afce3ec45d5391146e39e4ba0000919208a4356021f3803142b704faaa998422578c2658809879caa68e8d09afce3ec460980c8600d451b8e792e81d5391000290d5907006f98e630e184010004ae55400ce989e006c506c8a156e01d7d71f62345c8751d222ea9c88a371cec5ca0001486ac0441241f2d5f2808422c8107b1f41ac7909afc416f800071e010435f23e121001106bdc21ebec85be2416f8000246483c7804106218f8c0293d6fa4edbe13f64a50594143658515e1f5378200123241e3c42df1008422de907b772780149db7627ec94a0b28286cb109afc28af0fa9bc100091920f1e41483084be100841d8b90d63a42d8d10963043d7d800e3c02105be000842d8d109630828042117bc83deea0d7b84341010703b079eda135f843d7d8075f4c68733171bcc7c773231eec9c7e8096d2c506cf1f6226a8039a91b069c6b9a51a068c63cc75a930d68cbf5972e962cb757d2d15d4b356b2c5589b171ef09cebbe736ee9ccbb772eec9cabb1728eb9c9bac724000d61ae14af7c000053da00ce9d262374748900062a0218f006422f78000053b800ce9d1e2274748880062a0218b00641ef740210963242d8d90f5f60038f00820c43106bdc0108348f20f,
0x100a4f5f693f64a5059471f61a5d9f81796869f1e83881ed30167b871e32fd65b821d52e962b7f1c32dd5f37b1a92cd5ab7919f2c5588716d6291a8ab2016ab5a72af69ea9da5aa9698aada6b7c794ac5a81ae7d850d96753783eedc62b5720eb1c93ae726ec9cabb772eee9ccbbd735e1dc4145786001232413581adf88062de27cb88ab2ea250b989390ca0a462909009bc350020dafbcbdb8a0dee240037d0e0de1bd37e706e19c49782ecfc00316f1085d4539731345c445c7d4c922d464834f51fd3617b714001bc37a6fce18bc1760dafbc0210d6fe425bb10b7c443d7d943659d4de080048c9049d906e3cfb80106d4f61ad385862ed614ba34a44ad250f83c64713c27c4c0921bdc4f5378200120b7d4fa1c1bf13d7da41a66adc34401c50003352ef4d3bbc34aeec4faaa95efacd5bea14af7de4ba0362e3c51b8e754e44002464826b0d73ec00e6a4609a71806945f9a317c6c5c78003586b8d54af7d60108682821204a119f082e7498f0ed6243465f2c8964ac84f3e920efa0043e7216f8887afbe3ec4452bdf774e65d7393000919209ac35c6adf50042120a8868208487d20f1e86423cd8dbd9982b3450003352ef4d3bbc34aeec87afbe3ec4483be814af7ddeb9a146e38001ac35c6ac8500913cfa4018a158627d574ba1cf2c465b1a3d0c44e7c1f03b050080a371ceddcbbac724000521ab01241df4008,
0x1aae6b41e44d8a6285fb80313eaec50ab796e37e5a0dc696899a421e89c1422684a27c0149eb58282ca4a1b2d146e39d9395762e50a2bc3ea6f04002404864e8d68a407afd8018a159a27d684c01eb30c7c0a56d4d5121b5748e0f191c5a0d51643313c00a4edfa1ac7e450d961416504fd92d682ad578a4d4b24e8fded0a371cef5cd3be737d4de0945786001232417ea00c50adc14ab144faaa99842a5d8e895e311b025769e8b5a1a0606c0041cbf307ad5e320788a616223839146e39e4ba076ee5dd5391076f080023ea9557eb49ad276fd0018a55a22855b89f5553087ccb41b92bc6235648cd210d34341111c1cc4c09028dc73be736ec5ca3aa722002a555f35a4ec1cbf3010835b720b7c00d80080939a0e52330f104d5cc2c7b4b964d4b86c0041adf8a0f6e0845b9c13018419f72135f9c7d869767e00f5ab93a00a4f5f6979686e2c7d3881ece1c78b821d4dfc70b7b1a8de467b7718c1c5b5cc35a330167cbf5972e962cb757d2cd5acb15632bd568a46a29f1e82b2016df1e52b16a0abda7aad69caada6aa9698a9da59ae7d88fded55e2924fd9294165050d9603b7841bdc4945787e1dc43be736ef5cd3ba732eddcbbb272aeb9c9bac724ea9c8fbb718ad5c875378200123241358fc9b6a0c0100100020b7c000cf10093b4c6851b1412b219414804de01d7d2135f90600ac1f03a845b9a0f6e0419f713a,
0x1286cb4d6bf9482fd437b8928af0fddb8c76ee5dd5391ea6f04002464864e852bfd0041b54d06b523658c7591304d6925b554840e0008377f71643313c00a4fd9355d28d588a714165250d96b7718d2bd56b8f1ff31d6a3902073216c1767e05e5a1a7c7a0e207b4c059ee1c78cbf596e08754ba58adfc70cb757cdec6a4b356ade467cb15621c5b5b7c794ac5a81ae7be6b5fca417ea1bdc483b784515e1f53783eedc63ac724eb9c9bb272aeddcbbba732ef5cd787710f15cf3c273aea9c880048c90c9d0a5078ff1ee20c010024e6a116f683dbca0b63104c0690800841dfd31412aca05ab11112c7c54b17138c3c414804e92514fc7d4c922d464834f51ed2e06c0041ad38599325614ba35d49ad250c55126643d7da135f91843990b6fa435c071f61a50d9686f713d4de080048c90dbeb766fce19c8b780e09f4bb93d06efec915303fa83004002000845ef20f7ba82df000539c024e6c1402104c060075f484d7e000e3cc398b31e620ca58a9077f40041ca2306e861a58e069036c1eb6a96eafa5a2ba148fe2a8933aa44dc1dbc2764e55d8b940009012193a35afe4008394100dd03b421892b95509e006285fbc520b313024c470744f00293f64c0f5fb54b2515589e94165250d9683b784ea9c88a371c515e1f53782001202432746b4523f80020dd17839434d3c74b491b92ed61cb556e0ede13b772eec5ca000,
0x12bc1c00130f1861b5399aa00edf4d81a31ab6e55c4b556e280019a977a69dde1a577627d554af8089e4aea772b89d4ada732b5610bad7e2c25e5e89ad7f2ac9a99af806295feb4241311c1db4843d1342513e00a4f5ac2417ea5059494365a1bdc49b171eec5ca0a371cea9c8945787d4de0f87710001232432740f43527d80a20a3da602ecf48b8b5c6ec68838002b64f31870c254ed2836a73b726bcd53eb6fb008d6bf9482fd55935335f00c52bfd0dee27ddb8cf0ee20002464864e89f86a2f1615392744ec9e257c04016acda8ab16a0abda7aad69caada6aa9698a9da5ab5721eedc60001486be0180000a75404be8006f9a0c01520d0058a8da630389890d196aada5c2bf964ac84f00300ebe850ab861c30b8fb11b706c0d53eb564d4cd6bf9482fd452bfd762e51da39675ce4c51b8ef0ee20002464864e89fb7d95e6ba01008422df907b1c21401084c0041af7105be0012ffc03afa21ebed09afc21ae04a1b2dea6f04002464864ff8f30f626c658a106802000029d500672a0c0168260340030f00cc5004109800010848122160720b9d283a7840010e218c4d8c906012ffcd85b9570ac9a98a00066bc6309f554ec5ca78771028dc73aa722000523776fb2b9ff0020d6a0c36a5db165eebf16169e8d1a12098a416a2383b27c0149eb58078ff13e3d07043a838b6b6ee31958b5035cf7e5d2c595eab4a0b29,
0x127ec981ec0735f00c52bfd35afe520bf5282ca4a1b2d768e59d7393754e44a2bc3ea6f04002464864ea05b780080010700800672908b7b82603506bdc210011870c200ebe887afb426bf085b7d416f8004c0921ae018c0e2970afd890d1964acb8fb11354fae572aa13d0209e00527ec981ec07282ca4a1b2d35f00c52bfd35afe520bf5754e47a9bc128af0dd7393768e58002464864e88340a7fe41df410f5f7c7d888001486ad89b19218026048042120d883be68628080100000a81004be9a68e8c86b80216df509afc21ebed96908e3ebe4d500700e79cd18d5636f6666adc96aadc50003352ef4d3bbc34aeecd7c03362e3de4ba0762e5051b8e000918a11ac1484f44f408000025f480339642dbf51721e8400420f74c835d2a0b74801502534746c3840a135f91e92d17679c5c44932d210cac82329200c947df1f5f2dd8d14814e26a8038073cf6c9e637d36068c6ab1b7b33356e4cb5b53256b4c55a56e55c4b556e280019a977a69dde1a577627d602a73696f4db3814fa1aa02d892ef610baa7c7a0ac603354486d351634843d16433c500ab1342513e00a4f5ac14165250d969ad7f2905faab26a66be018a57fa6c5c7bc9740f1dcfbc573cf05ce3b172828dc73b472c515e1f87711d4de080048c90c9d03d80e00c50ace13eb02e21c0b7a6d451b8e77ae69da396000291a6355563019af9767a45c5ae27b,
0x175ce4dd6392001542aad638931441e31a14b044008394180dd0c3452ced20ba5814c76113806a0041b53fc7c1132104f1767e05e5a1a7c7a0e08753811c8dfc708716d6dec6a37919ee207b3871e2df1e52b16a06b8039ad81e6a46c1a71ae694681ab19868c63cc059f2fd65cba58b2e560cb757d2d15d4b356b2c5588a481cc68f2b0f3994888bd1721a8300420f6e2c40e73183becb101d4d25b53c98551267560a0c4807d12c21c4c0911502e83d6ae8fded2135f904c064140210700d43006a845ba106008425bb10b6f8435bf90f5f64ea0594365a0ede106f713e1dc47bb7186c5c7bbd734ee9ccbb772eed1cb3b272aec5ca3ae726eb1c975378200123243e3c82802c100020dd0c039418d206db4519d2c558cb45740ede13b1728eb1c9000aa11241e0a535b03c008394280dd053461a4d10669ac7d72c9594b055d2b95509e81a6ae061af8060ede13ae726eb1c93aa722002a654eab312a26c55078cb58731b1490380083746a0e50d3511d8d246e1ac7b32f563cb556e280019a977a69dde1a57766be0183b784ee5cc3b172828dc7000ab31362a83c6362904f40d00627d550a15b92bc614cc21028dc73aa722f25d000065ac38521ab8180210890f41e4390690da2c73002000006f9a0980c20d02905be001302486b80426bf003afae3ec458c0e2624345870c2354fae5c2bf964aca572aa13d0209e005,
0x12500f5aba3f7b51502ec4c0911201f558283544998075f504c0641802b07c0e906008425bb10b6f8435bf93a81650d9690f5f61bdc4f87711eedc63bd734ee9ccbb772eec9cabae726eb1c93aa723d4de080048c90f8f4ae83245a911e64150420f81d20c01084b76216df086b7f27502ca1b2d21ebefa9bc100091921f1e6360160c41000800105be0006f9804be9355048d7c0335b059a1c1588e0e6a592807ad5d1fbda8a8176260488900faac141aa24cc03afa20c01084b76216df086b7f27502ca1b2d21ebefa9bc100091921f1e13c2920baaa13c00e578c414305052c0f754e4451b8e001542acc4989b1541e34235b058008394100dd0383b784002a5446078d0e0a80106e8d41ca1a6a23b1a48dc97ab1e5aab7076f09dcb98762e500055989b1541e1ad143050018a156e27d554b41ab2bc5f0a371cec5ca3aa722000521a382641a66adc34401c50003352ef4d3bbc34aeec4faaa95efacd7c03792e80d8b8f146e39d5391000290d51ac8240041ba2807292da69786b663ac4a80b2ea68360020d6a0a438a32ecfc0bcb434f8f41c78ff7043a9c08e46fe38438b6b6f6351bc8cf7103d9c38f16f8f2958b5035c01cd58e6352360d38d734a340d18c735b03e63ad4980b3e5facb974b165cac196eafa5a2ba966ad658ab1076f0837b89f0ee23ddb8c362e3de139d77ae69dd39976ee5dda396764e55d8b94,
0x158ae3c7fcc75a89f1e82b16a06b9ef8075f443d7da135f9c7d869768386b60ea4401290e0da417ea8fded1457861bdc4a49789eedc63c273aeddcbbbe736ea9c8f53782001230a52800de0f0010728e81ba186a63c1a40db07adaaa8934ab450e5a2ba97eb2c1dbc2774e65d8b94000914529ad83ad0cbc3f04f8f41c10ea6fe38438b6b6f6351bc8cf7103d9c38f16f8f2958b5035cf7e58ab1966ad65babe974b165facb980b3fc3b88f76e31deb9a774e65dbb97764e55d7393758e48000a52ec6b20e3432f0fc13e3d07043a9bf8e10e2dadbd8d46f233dc40f670e3c5be3ca562d40d73df980b3e5facb974b165babe966ad658ab1149048d5b112eec378f41a35b059a1c1507ad5e2a05d8981222403e88e0e49d40bab0506a8933a964a11fbdaf0ee23ddb8c77ae69dd39976ee5dd939575ce4dd639200091921c1b8200100020b7c0025f40037cc6aa090a555b2ba0c906008435bf9096ec42dbe10f5f601d7d14365a6b60b34382b11c1cd4b2500f5aba3f7b51502ec4c0911201f13a817560a0d51266ea9c8f5378200123243e3d0680106b4de1b52e48112b1e8413153b4c38e68080000160c1767e05e5a1a7c7a0e087537f1c21c5b5b7b1a8de467b881ece1c78b7718cdf1e52b16a000cf11ae7bec6a08cc059f2fd65cba58b2dd5f4b356b2c5588a482e27d55554275588a74500a66b60b34382b11c1cd4b,
0x1626c658f80984400835a910da976c8982afc585aaa446848262c06888e0f0a000527ed649eb58276d5c1e4204f8f4038b6b7103d9bb8c6562d40d73df35b076602cf95eab4a1b2e48802521c1b482fd51fbda0dee24a2bc3f76e31deb9a754e47a9bc1492f100024614b0840210904c41c08c223df058e880883ec4c47c7f4d7608b6b46424435c010b6fb1282213c00a4ec2c13f0951491944c438c9c5931f152c8c58b1a146c805734e2f6d20ba49353122d45c8f52b2194148c52162941d844e01a80106d535638c059230b658c7352474d592335a4960e00083783c5059555126955c9f55a287578a556229e50d9737c794e1c78cbf596e207b4c059edec6a4b356a1c5b5b8b1f530d68b821d52e962b8f1ff31d6a27c7a0ac5a81ae7be43d7df1f61a5da0e1ad83a91004a43836905faa3f7b4515e186f7120ede1753782925e27bb718f09cebb772eef9cdbae726ef5cd3ba732001230a5079080000033e2014e84250550580910800841c0ec1e7b601d7d10f5f684d7e000e3cc858db2264c4288631201107ded80939b07c0ec130184180210d6fe425bb10b6f84e80293d0d44fc37c5b48b17d2531a146c9c59323162c3c4135730ad6cc748650b24d4cc8f52d1ed2e59352f65d4d06c0041ad3858b2f7614ba34f45cd250c55126955c9f55e295588a794365cdf1e537718d2bd568716d6e2c7d4c35a2e08754ba,
0x11df2d06e0a371cee9ccbb1728000523496a46b6140042160388480d20e0300010e21904e1380841ee9906bdc00a8108381da68e8e0f3db422f7886be4416f8109afc00ebe99699964e6319298664660d8f97e6345e98a17261c57804b67e3ec353d35f2ecf48b8b5c0e000835c250db0913c95d4ee5713a95b4e656ace99ab2e636ca987b26612c8982b1e5fec617db145f2c2175afc584bcbd10dee24000a407ad0da4b4f6a2d49aa3566b0d69b027d84cd58853e9010000019cba2e43d0800841ee9906ba5416e9002a04a68e8d87081426bf23d25a2ecf38b889200e79d969086564119490064a3ef8fb116ec68a40a71636f64d5007b64f31be9b035a37266adc996b6a64ad698ab4adcab896aadc50003352ef4d3bbc34aeec4fac954e6fee19bdb8a705c3a8a712a44d1c13564d4cd7c03362e3de4ba078ee7de2b9e782e71d8b94146e39dd399f0ee20000a4693616c75900d70940210b01c41df3412394008000053d508211909800435f200984443d7d8075f4c7475b151b4c7876b181c4c4868b0e185c7d889aa00e6b477cbd58d2d55b4be5912e15fcb2564278018a15706a4609a71806945fdc03776e0d84ae7fce114437c4e6dd92e9a3826ac9a99af8066c5c7bb9730ec5ca3ba732ed1cb3ae72628dc778771000052352aff616c686d8480108582320e0840010e2184221042305043204c233e0000521ab,
0x11a2c4ce94b25650580909e7d24200210b02f060ec9077d0022173151b52d61641384e435c090f5f7c7d889aa82450d9724401290e0da417ea8fded1af80629610bae727d4de0a497880012313f3590bc0210b06e4241b43140441df30020000150232d818c3e16a0b7c001d7d53474684d7e3151b52d61641384e43d7df1f622000521ab2180221700842243d0790e41a4428b1cca3a75802000006728000064250498a008414c3e1680842243d0690da2c73107be5416f8002000013088019ca63c3b58c0e2624345870c297cb225c2bf964aca572aa13c00c50ab700ebe909afce3ec45dd399768e59d7393754e4451b8e762e50000a435704a5ac2c01083486a0f7cb458e64b41b4c3a062116eac50eab2c4080100020b62e025f40037cd0600ac1384e41802534746435bf9096ec42dbe2135f843d7d8075f5c7d889aa8246b5fa54b253578a55682b050d9724401290e0da417ea8fded0a5843d4de0a497880012313b8570a5b0a596b6931aca496ae91daaa446a68f1a823769c8cda421e6848263207b8bc1c22e06e8b41ae2c0688ac18e2a85f8a616e2684b88e0f0a000527ed649db57286cb92200948706d20bf547ef6852c2128af0fa9bc1492f10002462780f61500313eb2450ab8b866f2dc1ae560f40d6c284fb099d8b94774e6451b8e0000f5a1b4969ed45a93546acd605235a6c10a40189f5902855bcbf,
0x17160018a37c720e49bdb794f96161f0062ee2bcba8802e61fcb887e2de1f646a928f4978360022f2d0c38c3c4f26053b9794ea5bd3996e4f657c35a5bb2260ac597bb0a5d2bf9602f6e2837b89f0ee200030f690c85a7354710d09bba7d87a2c0bc3d2918a50bbb5f2e2d70003547109e9392744ec9e038c3c1b4c50eccb58590640c41301e4321d0088726aa090001486b21d9d26243460b012964ac88400413cfa4858178307658a8da96b0b209c2735f00c83be80110e4d541275ce4c87c36000290d610c8750b886be4e3f0d0000a43560221cba34270dc00534870bf38fc3400084e1bafbe3f0d00010f86cbeb8fc3400001e1ab0c48d0cc0071f8690c921c1b482fd51fbda00091a19c090110b98c0e262434486b80970afe592b2e3ec444f408355048d6c312790c052c21286cb922009492f13a9bc175ce4dda3960009011f2464850c8008374900e50d3591f8d246e4c55a52d55b8a000627d554af189580a60a584313024c5c0dad0e0ac470740f5ac13c86152c94a4401290e0da417ea8fded03b784f05ce3b172828dc73aa722925e200048c6b61880106e93c1ca306ba409a78e9992b5a5dac314000c4faaa95e310d642f687056300748a416a2383b27c014a0b2a07b0aaa5929ac8544a1b2e48802521c1b482fd51fbda14b0849dc2b076f09e2b9e76ee5c51b8e754e44a2bc3ea6f0524bc40009189e430,
0x10924f223c4d4340e000837422d18694b2891590a9b283fcc80fa42d0630941510800841c08d4f263058e894365e0f62354a256c38e6c1384e8fde31ac8760ede124686643e1b75378200052009218d208531289200c50c4513eac851b8e75ce4c000a4012c4990cb2890014a084627e1162521468c34a592b213c00c50ad62761226410289a869ae2513590eca2bc375ce4c51b8e78ae78000a4284d22a75652780e623805282d689fb5927ad609db57286d99209274864a12292928af0c0023e01352c1ec4675a9f5a1a7b6849d59fa7367c5e0031778885c6219758845ce2096f8801c61fb7a3536d95a3471a6df4d85b9570e0cdd5bf588d547acc159a6b21db893857156739338973d6dab26a66be01f877105edc53ae726f1dcfbbd734eddcbbb172800052009624c8450cb288a00835a690daa4a3f88e9182bc37b89000c4990b886f61c0bbc440149ecb5a7d2d89e4b52772d36093506a0041b5392756649cd98c801249fdc586f713e1dc4000624df1a337b0e05c6218020daa4835a699182b63f88d0dee24003886f61c0bac420041b54206b4d321850c7f1181bdc4800704dec3817388200836a720d69a6400918fe22837b89000df1bd8702df100031751285bc5b1791605cc561711165ddb3c804ed25951c8c5291fd3717b71400004b7c6a8e21c937b0e30fc052757629cdd5a7b2e41b539a792e29dcb827f,
0x18a85c6299758845ce2096f8801c61f97b71400004b826a8e21c937f6f69f1be4550149ed9ea796789dd9da756749cd9ca7f717e1dc40004f81c0bbc540041ad3c06d4e520c4cc801241bdc48006fedf0381718a604c8544982c744000a4012431a43128a4acc4f003b6e6a450ad76f69bae61c30e0cc9c83b14e8ec95935335f00e3f08b4e6cc5d7393146e39e2b9ef0ee20000a42e21b1bcc5189c9d59917000c5de2797989a5d6211738825be2007187ede0d337a352e4ce2389384e0cdd37d3616d1585b656973d6ddc559d6fd625b95702800189f55d2cc694b119ad1d0835547cd15050360020e62644b8964f6255662a9574a3d562815349732a402c84fab1a3d0c44e7c2f06909014c1f03b050082b26a66be019ac87650d97f877105edc53ac724eb9c9bc773eef5cd3b772eec5ca0a371c0ede1246867d4de08001480241e34820f1400106d5081ad30c861491f44406f7120018831b704de43817789e9c8363b29002480037c6f29d0b8c4e75a9f5a1a7b6849d59fa7367de1dc40000e05e6268052821049f840890839a20cd960ab84f003142b689d84899441626a1a6bc954d643b28af0dd6392146e39e3b9f000290a1348a9959c9e039898014a084627e1149d84328af0c0014227912e258cd960ab9a2a0a13c00c1b001142fdc1ca1a8a4166260493590edd6392146e381dbc20002901e348a9955c9ec4a,
0x18960e0008378aed3071cb857ed18694b2564278018a156f2d06e3488ac50d9783d88d52895b0e39b04e13a3f78c6b21dbc573cf1dcfbb772e515e1a4686643e1b03b785d4de0bae72628dc73b1728ed1cb787710ef5cd3ac724f09ce8001480248613c641170481787a45ddb3c7f4dc00004b476f69c93b2782e01c62d8062ea250b98ac2ded6cbbb679009da462940e1164b8c4e2f2f353a96f4e65bac2c3e2f6e28000096f2dedbe388620c518db82724e413e45a00c5de279738825d62116f8805edc50006f2dedbe388620c6dc11782e01c22c80527e1009e83f89083aa692e62273e0a01020c0108582b2120aa121f42821a09d8656425222ca40aba904a2bc348d0cc87c360000248614268a0e5aa4588964f42a44a42114113800284d1da68378aeff9be4554fb0f5bb1a2b64ab2578c468681a2383b27c014a08686f46a62ca3fb6cad1bf1b2726711c49c26aa3d5c19ba96634add2bdb9eb6ee2ace982b36dfac468e8405000389712c4fabb27a1249d84896e37e26a1969e8b9a5a2106c0041ca1bab8522ab93faa64e2a81366407d18d9e962e7758a1d984a0ae0f01f8340660c8172140108481282e7498945220f1415935335f00ca1b2f07b11aa512b61c73609c2747ef18d643b754e44a2bc375ce4dd939578ee7ddeb9a76ee5c51b8e076f092343321f0dba9bc1f0ee20000a4012431a445600c5e626977,
0x11ead522c0380020de2bb4c1c72e15fb4419b2c15714365e0f62354a256c38e6c1384e8fde337d3616e55b37a3536d959b461a52c95937834d6d15789e0062855bcb41b8d222b1ac876ac9a99af80641c14c253eac823017b714eddcb90f86c91a19f87710eb1c90a371cec5ca3ae726ef5cd7537820ede13b472cec9ca8001480248613d8c219a2c242279172ae9476a91601c00106f15da60e3970afda30d2964ac9a20cd960ab84f003142ade5a0dc691158a1b2f07b11aa512b61c73609c2747ef18d643b48d0cfa9bc121f0d9d6392146e39d8b94076f09d7393768e58000a40124319046000c5bc421751285cc561791211f5341776cf2013b48c5291fd3717b71400004b7968ededbe3882e01c62fa6e0e114e3f08b000dedbfb7c2e31780106d4e41ad3c48012d20c4d97600c5ce2097989a5d62116f8801bdc497b714001bdb7f6f8e218ab167045c03845d8b25e6268718b65c6272753129e4b52772d29ccb459631d608b6a7c8b4e44e1dcd5ab3208135c4a0e4ce2383375180395cf5b36fd6113a00b32882cba1d250420b5e4aad3918c4841d598aa5562815349732a402c68f43153b4c44e7c2f06907c0ec1802b0500813f0ce4180245848442c15d5d28f090fa37834d6d157b7a3536d959b5a1fd31969b7d3616e55b389385715664c01ead522c34419b2c1572b26a66be0190902505ce93122635390a44b,
0x19162a0bb0062e7104bcc4d2eb108b7c400e317dc49c2b8ab32600f56a8900b8c5e8b01a1c29bb7066e9be9b070c6f5bf1b26f46a5bc1a6280016e0ac6b7eb0adcab6b84b26dd2bcb6caceda2af27e1889d86013c00e2b23b142ade5e0ec9743a5a9428968371a823669c8c5a321369086d5935335f00ea71326247460b814aa04d98a1d9832062ab1406347a20f820ab05098e1eb842092ad94463e7c211028286cbc1ec46a944ad871cd82603c8646247ef18d643b0dee24bdb8a77ae68a2bc3772e61dbb97762e51dd399764e55d7393758e4851b8e48d0cfa9bc1f0ee20000a40124f01cc634611482d34f1d24f802cbb5844ec275be375139123828bb54c9c3173bac50ec9410ad0680cc1902f1411590a0095549d909024c65ffc173a4c4898d4e42912e2593d8c241c14c253eac82300718be5c62f389385715664c01ead522c0380020de2bb7d360d3071b7e364d286fb7a352d186937834cd1066db956d2e15fdba5792d95ddb65672c9595b455f2c15709e0062855bcb41b8d222b14365e0f62354a256c38e6c1384eac9a99af8068fde31ac876515e1bb772e91a1990f86cef5cd03b784ec5ca3b472cec9cabae726eb1c90a371dd4de0f877100005200921918a2097200ce0cdd1778896fd613137ff2e874b18276d39185544571482cc510a85be201758845e6268718be5c62f37e3656e95e389385715664c0,
0x12131aa14353476d210d0388d156ca256876ec7cf632c4046b21dc308ce435f20098cb13024c570c291a19a497894d21c71f8680005213d84400e3480106e95c1ea436c2429aa8f599ab7260acd14000c4fc663590ee2c8668c81e41dbc2792e81deb9a146e38000a427b5a41c46800842c1b90906c41c1a90f86c000864308ce0041ea1606e819a30d2684312592b295caaa2383a8941101dbc275ce4dd53910006b49e83813f198008394760dd033521ded08624be5912b95509e81b15c30c540bd13024c470744f23203d88d56ca255828552895b1f3e0c70f5b1a3d0c38e6c220510841241f04104c0790c8c48fde31ac8760ede13ba732ea9c8a46866000520098ca00836a8e0d69aa458a8b1e5fec196c2ec0193e4552e3179bf1b2b74af65b8df69688227851280014b9c412f3134bac422df1009f85a0e30fe29a2f6f46a5c31bd726711c49c27066e9a78e96fa6c2db2b4b84b2ae7adbb8ab3adfac4976b0edcab814000c9d84813eb2226a1996634a5f8ef6930a1a3a106aa8f9a9a3806c0041cc6389712d5935335f00ea81366287660c818aac5018d1e883e082ad94463e7c211028aba51d909f58480b0a1b2f07b11aa512b61c7360980f2191891fbc63590ec37b892f6e29d939528af0dd7393774e65e3b9f77ae69dbb97762e5051b8e076f0923433ea6f07c3b880002900493c8c800836a870d6a26440a5,
0x113eaa850adc95e3126610a6871b9b02583590ec9ec6c61f1bc04c65146e39d5391792e80000a4ad20e63800000a730019cb82709c86be4a2f1b505be000f0d78fc3421f0d80000861f1bc0294307a5041e13f0764ec1cc4641152c9514578691a198002780e5a1b0e8dc0210890f41e4390690d4270dc0020aa2f1b4e651721ec389521001152a0aa0f2348348cb42189498f74ae554c78a209e0075691d8a1828d4a1403d43ed210d8388d1560a155026d5a1dbb1c3d4c50eab2c408010000038d308c12c200430600a9068d715c30c540bd13024c470746b21da0b7c104e1390d7c802632a4686684e1bbaa72228dc72497894d21c00786a43e1b71f8680005213d8d8aa84f40d95e3101eb586868212094d0711a2a592aab050ab1150ad0edd879cc6387a98d1e464c7e996204a2e43c0200042002001c6941ec721502f84609e0f01f214012104232131a906bdc3590ed05be082709c86be40131962383a8981262a05e754e4523433492f129a43800f0d509c37e3f0d087c360002909e9068d6456901e04200218c13b41e46aaa22ba4c7b9a60e363c5125c2bfab48ec4f40d6a50a01ea1f69086c1c468ab050aa8136ad0edd8e1ea6347918a1d5658810020000071a61182684008a0f01e83a06e0c0163590ed05be0013196260498a21522a05e8ae18509c3748d0cdda396492f129a43800f0d78fc340002909ea0c,
0x18988463d2a192c2dc360022e801835bce2f313437b892f6e28003772e01c0b73922e45da3c8062de210bb8952ea250b98938fa9a0bcb689009d8bdb8a0000f58a3796f85c038c7800c5bc421751285dc571731591f5341796d12013b48c5281c23b3913877356acc8204d7129b893851843adc5598ca4fe4c01eb0b418b54486420024590d241c0d3213e5074ef10b6394a48ed20228435f230f8de02632b763456c955b7834d6d1579718bcde8d4db6566df4d85b956cdf8d95ba578ac9a99af806c642bc51458d3071cb857e278018a156e5080293f8e84f6361418e64edaba3f78c6b21d97b714f15cf3bd73443e1b71f868515e1bb472c28dc73b1729e1dc43b272aeb9c9bac724ea9c88001480f401cb541f1dd4ec941681b00117200c1ade71778ea5e6269758845be2006f7125edc500061cdddbdb7c2e0e21aeb900e11d94f06c005660c986b4b49f22a47b1021bdc480061cdddaeb900e05de3abf9484d6520b25276d5d1fbc6ea6f04001ad07a4fe3a4286a68f1a421e8ac18e2684b3590ec000a407a506398052860f4a084b27e12a232098988789db570791c5b090a69237266adc96aadc5000313eaaa578c447ef18d643b27b1b187c6f0131941cc7028af0de4ba0762e5051b8e754e44000a4ad2d0a390052821ec9f87a2761e232a5706c004a1b2f28af0c1dbc2ea6f05234330004f2b48386c00f238803,
0x169c8ce641029803d62985c6b894daa24363678a308758b21a60f81d6527f5909f220cf7298922a524710600842244907911a3874d8a04c8991ed5935335f00d05be021af9187c6f013194a100527f1d09ec6c2831cc9db5747ef18d643b2f6e29e2b9e77ae69dd399764e55d7393758e49d539176ee5c51b8ee3f0d109c3728af0fc3b880002901e8038ff1f0bbc752eb108b9c41000c39aeb826eededc43902e01c23f2840d9146430a0000291c13792e31f54948c1541b00116e00c1ade717989a1bdc497b714001bbb880e05c8ba1762e11f00ac193a8419ee51c220830042118f483e3bcb41b8d210f31509a82df010d7c80263294200a4fe3a13d8d85063993b6ae8fde31ac877c7e1a21386e515e18001480f401c4c8f6a8836002b3465035a5a4f91523d8812ed1e4b9c41726712e7ad9994415af2568c61ddc19ba656802dfac285e0d25d0e920c011a72332160bc8482d8a6172159f984e7d98d9e3a5c4869511fa4646086be461f1bc04c656ec68ad92ab6461b22da476ac3e2612d064e1c62fa4c6b43fa632d32df10038c782e3179bf1b2b74af1bc1a6b68abd8a84d2840149fc7427b1b0a0c73276d5d1fbc66f46a6db2b36fa6c2dcab613c00c50ab7968371a421e3590ed5935335f00c37b8978ee7ddbb9721f0dbc3b88762e5051b8e75ce4ca2bc3758e49d9395784e75df39b754e478fc340002901e803,
0x18760f00083740ed0a3954b254c3e378098ca0e63856876eeb1c90a371c925e203b78491a19945787e1dc4000148cb438c875696dcd4cb31a4ded3734742d1f847c4a08ec48e84160244200210b90ac523c37d3616e55c0a000627e4220d7b841c0841539cc4444c7d4d0ac9a99af806435f214200a4fe3a13d8d85063993b6ae8fde31ac876010000038fe02632bae72643e1b3b172828dc771f86801e1a945787e1dc40001480f4389702eede6431124200228e1d741ec720c817416f8109c37e3f0d00000800a8318a90b90a0108581921204a0d9db82e7418b85262611e27a26896859a50df68c34a5b2bb964ac886be42840149fc7427b1b0a0c73276d5d1fbc63590ec020000071fc04c6521f0d9d939575ce4c03c3528af0f8fc340002901e90613f210cb59d3349d1ae27c705d4de0800286d80389782e320ccd59c32e9f1c1a766bbd4de0800286d80389782e72080317514e5bc4248b51f1f53438637ade0d35c25936d15789e006285625be374e0943487900ac9a99af8065edc53ba732eb1c90a371ceddcbf87710000520712f05d8b8172902018ba8a22de27cbdb8a0005e0bb1702e521e400062ee28cba8a72e6268b788490ca1a45a8f9069f23ea682f2da03847e2e31f5c89c3712709c31bd6fc6c9bd1a96f0699bb1a27066eae6ad5b8ab32e12c9b74af2db2b3b68abed92abb7eb084f0039743a450acd,
0x1734eddcbbb1729e1dc400786a925e203b78491a199457860005232d2e0286460cd68a83e583b6890109ca9c9ba2b755935335f00d8a04c898879a48dc96aadca100527f1d09ec6c2831cc9db570780041ba076851caa592a61f1bc04c650731c2b43b747ef18d643b28af0d24bc4076f0923433762e53c3b88792e80000a465a285bb3119171e4b98a12de24643a849029c8360020d6f3837b890001c0b837c704e48bb377914969bb3ac68a83c35002b3a66a240420daa993e45462113e4c0bc8f6205b0a598c81f037b89000c3996b4307a50c38379704e518d9779129a835002b065b036aa64f91524c0bc2ec018bac422e7104b7c406f46a6db2b4966349a3a1689411d891d082c0488400421721506bdc20e0420a9ce6221098a04c89283e2621e688335ca9c9712709c19ba6fa6c1a48dc960ac2e8addb8ab3adfac4b72ae25aab714000c4faaf564d4cd7c0321af90a100527f1d09ec6c2831cc9db5747ef18d643b00800001c7f0780041ba076851caa592a61f1bc1cc70ad0edc04c652f313438c870dee24bdb8a75ce4c87c36e3f0d1d6392792e81deb9a76ee5dd8b94146e3803c35492f101dbc248d0cca2bc3f0ee20000a465a5c2da48819ad1507cb0561120210a0006c404409f55f1f133db534cde6431769025c6419739045e5b42b26a66be01b614b31903e14200a4fe3a13d8d85063993b6ae8fde31ac,
0x1764e545248f0012de4a2ba762e505248f0012d249ab575ce4c5248f0012ce492b1758e485248f0012c648aad754e445248f0012be4800000680802a0465b23a1846721af9004c6500f0d69a438e3f0d0000a491ef798f8644200222ba3c41af7107bdd6a43bc8381062e14a5f2ca82a73a27a26b866f588c8b69437dc3a896ee96a5b2bd0d400add9b262813036a726ff14e2621e91629a400928f61f9be9b0692370b848cb72ae25aab714000c4fc8d0e321c020000071fca100527f1d0a0c73276d5c1e00106e81da14720731c2b43b7564d4cd7c0347ef18d643b416f8086be427b1b2a592a61f1bc04c6500f0d509c37e3f0d1dd399764e5437b89762e5051b8e28af0c1dbc2492f1123433f0ee20000a465b2382131039d12507c14020d10669069092c15714200a4fe3a13d8d85063993b6ae8fde31ac876010000038fe02632bac72401e1a9457860005203d13f234e831308f0580944b42c420023461a442e42cb2568835ee5b735241c0837b8b3054e7311916dde45177912c682e31409914919c4c43ce54e4b93388e24e1383374d3c74b7d360d246e5d15bb73d6ddc559d6fd624bb5876e55c4b556e435f214200a4fe3a13d8d85063993b6ae8fde31ac876010000038fe0f00083740ed0a3954b254c3e378398e15a1db8098ca5e62687190ede0d35b4910ac9a99af80643e1b3ae727c7e1a3c9740f1dcfbbd,
0x147313d113531e0d2c7013b0904f42494393c515e1cbf92f2de4a0008980e4d6ca27e0dfcd9b7b354de4d3b88382e1cdf382372ac9a9dbb3636dcd45b534b710e05c33796f8dc1af6a0d507a3531e0d387434b1c0d1c69b4519cac1b29ac8385e626f87711eedc64c09312fe4bcba92d2de4a4b39252c6488a491e0003837d2ed28470b7e4f66b9efd862ec6b47034a4451382813e00a50431c57472d4e4f93b0904f424cb79282924794393c515e18008980e436a7d9403c5c328d35cf7ec718035a3c25fc9714923c0006d4fad4e4fb2f48d0cfa9bc107b2740014393d12c9e83a8948562320968e5b5a1961b069b6bfa5d0d800835c9c28726d3e4540e2dadbd8d46ee318bb41c35cf7cd6b6a0dee245248f96724a57c900000f64e8052821a09f85a27a1262ca448a68d226a1f6a8609a717b6905d2c8291b14a0ec22706f8f2958b507103d9c10ea4f9150bb41c0e2dac9db5747ef60d73df35ada8a1c9b28af0c5248f97525a60498f76e300003d0d727026c4d43ec504ab482e920137d844e01a80106d4bb5f8b0b4241311c1eb0f8de025b337c794ac5a837718c9f22a1768381c5b59ae7be6b5b506f71229247caf921eedc600007a50e4dade792e805248f0013324d2d878ae785248f0013224cacf77ae685248f0013024c2cb774e645248f0012fe4bac576ee5c5248f0012ea4b2c1768e585248f0012e64aabe,
0x17133224ccb992a0f64e83b78491a198000e0df5941af95a00836ca90d6a6dc810335cf7cd69016ba9393e454aca54a4a8b50dee266449914923d234330001c0bbb2806f2b255328952c504a836002c5c4e311112c7c54b0f1052013a03994120d3d47d4c922d4647b4b81b001390206dfc70b7919ee1c78b7718c1ad381ae7bf614ba1ad1b6d265427c8a85da5083b7840f64e86f7133224ccb79292c648cbf92f2be480a491f2d2498000e0df6264ab84e43419c1239b0b4ff80894641dfd71f86843e1b00063cc598830e62aca655192b30a7daea4e92a2d6b295248d0cc001774fae44368376512a4bc5894fcd311548413d5509e3183be010000033c507c0ec1c03441a53a117bcc7e5300940acb05db1a146c80574985492194148c520e5085b821d4e04723881ece1c789ae7be6b65106a0041b65031426b5410e0380020dd0ba7c8a891a1980786b0c2524cc9352ea4b4b992b3024c4bf92e2924786f7120ede103d93a00038177898d265400841f29506bdc416f8086be44270df8fc34000c559080842041a53980b1ea2da923a9142a6ad14548d0cc001774fa0e435b8663f298f9c250540100010800800ce990b6394a48ed1d222435f200786a43e1b71f8680018ab2101041907ca58ce4341c0008612900420d7b883deea117bc435f220b7c084e1bf1f86801e1a80062ac798b10601128c029410c64fc28457,
0x106441c184193b50b4ff90f86c00194b150132d00293d0cc4ec1f45847b125058360020e506b452ced50c15814c76414886a0041b53237919ee207b1ae7be6b65947c11353097a7c8a85da5093f09450425c4c95650e4f1457860ede103d93a1bdc4cb19233024c0a491e91a198000e0df588cb300a4f43313b07d1611ec494160d80083941ad507a34519c4fc2514109650e4f1457860ede103d93b3024c4b192200226d4d35b2c80293d0cc4ec2c45847b14916b541e8d38741ac7be6be580360020e511b4b95f2084e5522729f22a1769424fc251410971325594393c515e1cc09312ea4b0a491e0ede103d93a91a198000e0df58bcb100a4ec2c13d0e714916c6049ad38bdb5c32562941d985381a80106d4f4e4081b821d4dfc7093f09450425c4c9560d800839446d2e57c821389f22a1769435489c94393c515e186f7133224ccba92d2de4a03d93a0ede12468660003837d62e6be580020d69e436a7a6fe384d73dfb0c5d8d68e00dee265bc9414923c000704fb20da5caf00a4f42213b07d12d09449418d1c69b4519c6b1ef9af95a0e0008379585da5093f09450425c4c95650e4f1457872ce494b19222924783b7840f64e8000e0df5944ae00a4ec2993d0e714514c604a4d34bc35c3256254059853e1b00106b536e4081b811c89f22a13f09450425c4c957594a949516a0e0008379585da5094393c515e186f,
0x114923cd7cbc0006b25fb53f0ee20d7cbc000aca5f2776f92e8384bb0012065eb6b14923c384bb0006be5e4b96f92e8000709766b9a40db560d96dc9af358f7d5935335e3765a49314923fc3b88000df25d00527a1109d83e89684a24a0c68e5b5a2967b069b6c0a656f6351bc8cf35cf7cd6cb80700041ba186905d2c22740d800835a6f902256a893562b2dca084b27e12a264ab4f9150bb4a148d0cc37b8907b2741dbc214923e58c91967248a2bc3287278000706fb2e40293d0884ec1f44b42512607b471a650e4f1457862924783d93b2ce4900027c502a803935b2e0000033d8014e742304b0500810696c6b1ef9af96ac7a5520f7bac3e378099684fc2514109713255b2895cc5e58a3f2595349731196601e1a8a491e91a198000e0df58acb747b164330360024f0028394264edfa54e264c48e8416025578a59080095a1dbb223ee42e42b2c408010000033a74a88fd1d2248400420d7b882df010d7c952c9530f8ded1c69b541e80ede103d93a50e4f14578691a1990f86c925e253487001e1aa1386fc7e1a4c09312ce4900027c5011f315010838d690696c0149e8662761622c23d8a48b41b00169c5edaa18207329ac5283b20a44350020daa31c10ea7103d9c38f14f91509f84a28212e264ab9142a4bb4a1287278a2bc3076f081ec9d0dee265d4969812625fc970001c1beb1f35f2d40210902c4341990b,
0x18de02667b0e9a0002688818f532cbb4ce000c3a683670e12ecbb4ce000026678062f6e28b7cc02e7330b8cc12f3320baccd0005da670ba9333280017599a2e64ccca0005ce6625f0e12edbbcc90011ea65aa90e12edca4c7001266651a35652fad9cc6000dde648989032f5a44c50005e6641c85652fae84c3000e52639a0687311584c20016ce630db96924cd64bf000d22628c595f240d64bf000d0e623a914923cd64bf00174261b6514923cd64bf000ac2610929032f40017198224640cbd0005be603df]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 fn t → 5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

end PEqualNP.Outside.V_meta_95023__k8_aux.BaseCert

namespace PEqualNP.Outside.V_meta_95023__k8_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (6672207234428150642660387290336400695 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [13]⟩], 14⟩
theorem upper : HasCircuitSize 7 target 8 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![0, 1, 2, 6, 5, 3, 4]
def f0 (x : Fin 7 → Bool) : Bool := (6672529059163912222950036860497770295 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (375792420802475831 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 5 → Bool) : Bool := (87495991 : ℕ).testBit (tableIndex x)
def f3 (x : Fin 4 → Bool) : Bool := (5431 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 4 f3 4) : False := by
  have hk := PEqualNP.Outside.V_meta_95023__k8_aux.BaseCert.lower 4 h
  omega
theorem lower (h : HasCircuitSize 7 target 7) : False := by
  have h0 := PermInputs.relabel_size order target 7 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 false 6
    ⟨fun i => (1 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x false)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  have h2 := gate_elim 5 f1 true 5
    ⟨fun i => (9 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h1
  have eq2 : (fun x => f1 (Fin.snoc x true)) = f2 :=
    funext (by decide +kernel)
  rw [eq2] at h2
  have h3 := gate_elim 4 f2 false 4
    ⟨fun i => (12 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h2
  have eq3 : (fun x => f2 (Fin.snoc x false)) = f3 :=
    funext (by decide +kernel)
  rw [eq3] at h3
  exact baseLower h3
end PEqualNP.Outside.V_meta_95023__k8_aux
theorem PEqualNP.Outside.V_meta_95023__k8 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6672207234428150642660387290336400695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6672207234428150642660387290336400695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_95023__k8_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_95023__k8_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
