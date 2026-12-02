import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130053__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_direct {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_split_mono {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (h0 : T.testBit 0 = false)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] Tp V)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with hz | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hz g hg)
    obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => hno) (Or.inl h0) correct
    exact excludes hB hm k (by omega) (hTpEq ▸ run)
  · obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 17361641481138401520
def w1 : Nat := 18374966859414961920
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18446744069414584320
def w4 : Nat := 18446462603027742720
def w5 : Nat := 14757395258967641292
def w6 : Nat := 18374686483949813760
def w7 : Nat := 18446744073692774400
def w8 : Nat := 17294086455919964160
def w9 : Nat := 18446744072277895850
def w10 : Nat := 280375465148160
def w11 : Nat := 18229723555195321596
def w12 : Nat := 18422724877122972330
def w13 : Nat := 3689292520605548544
def w14 : Nat := 18158790778715962368
def w15 : Nat := 18374950366740541440
def w16 : Nat := 18442505391958978800
def w17 : Nat := 18229445395933298688
def w18 : Nat := 18446744073441177600
def w19 : Nat := 2863311530
def w20 : Nat := 1085086035472220160
def w21 : Nat := 14700029562624999168
def w22 : Nat := 3674993371882992384
def w23 : Nat := 67818908009165040
def w24 : Nat := 3674937296789962752
def w25 : Nat := 18158513701785698304
def w26 : Nat := 17361376567555522560
def w27 : Nat := 18446744073456906480
def w28 : Nat := 1080880403494997760
def w29 : Nat := 4042322160
def w30 : Nat := 18062524867779689130
def w31 : Nat := 72057589742960640
def w32 : Nat := 18446744069666242560
def w33 : Nat := 18446744073703959210
def w34 : Nat := 1080863910820577280
def w35 : Nat := 14757170082422194176
def w36 : Nat := 48038393173158570
def w37 : Nat := 18446744073692835840
def w38 : Nat := 17578658688232845552
def w39 : Nat := 1081144286285725440
def w40 : Nat := 67555025218437360
def w41 : Nat := 17294102948594384640
def w42 : Nat := 18446727516610621680
def w43 : Nat := 18446462603011031040
def w44 : Nat := 12658117352746560170
def w45 : Nat := 18226332609794863344
def w46 : Nat := 18446744073441116160
def w47 : Nat := 4294901760
def w48 : Nat := 216453157629263616
def w49 : Nat := 17361641481122672640
def w50 : Nat := 14699973487531969536
def w51 : Nat := 14699749187159851008
def w52 : Nat := 17577814263302516976
def w53 : Nat := 17293822573129236480
def w54 : Nat := 18446744073692839680
def w55 : Nat := 264913582878960
def w56 : Nat := 17361377598347673840
def w57 : Nat := 17510259238084079616
def w58 : Nat := 18442240478376099840
def w59 : Nat := 18216212550151634124
def w60 : Nat := 17361657973812822000
def w61 : Nat := 18229446478265057532
def w62 : Nat := 18062436906849446570
def w63 : Nat := 17361641481391042800
def w64 : Nat := 868082074056920076
def w65 : Nat := 18422812838053214890
def w66 : Nat := 3689348814738554880
def w67 : Nat := 4278190080
def w68 : Nat := 1085102592570167040
def w69 : Nat := 18442521884633399280
def w70 : Nat := 18446744069667225600
def w71 : Nat := 1152657617521213440
def w72 : Nat := 18226349102469283824
def w73 : Nat := 4289374890
def w74 : Nat := 18446744073709486080
def w75 : Nat := 71776119077928960
def w76 : Nat := 18446744073620093610
def w77 : Nat := 11184810
def w78 : Nat := 18374966859163299840
def w79 : Nat := 1085102592570163200
def w80 : Nat := 217017207094444032
def w81 : Nat := 18442241509168251120
def w82 : Nat := 17365598692207165440
def w83 : Nat := 18446744069666246400
def w84 : Nat := 17361641477096141040
def w85 : Nat := 12297829383899097770
def w86 : Nat := 18422818335611355050
def w87 : Nat := 216176080698999552
def w88 : Nat := 1152640029898506240
def w89 : Nat := 18446744073456844800
def w90 : Nat := 252641280
def w91 : Nat := 18374966855136771840
def w92 : Nat := 18378908608601456640
def w93 : Nat := 4278255360
def w94 : Nat := 18158777584576425984
def w95 : Nat := 18446744069414649600
def w96 : Nat := 3674990073348108288
def w97 : Nat := 18374686483960998570
def w98 : Nat := 71793706952294400
def w99 : Nat := 18446650250143378090
def w100 : Nat := 17524614461899665408
def w101 : Nat := 18446462602775101440
def w102 : Nat := 18446462598985482240
def w103 : Nat := 1085102592571146240
def w104 : Nat := 4294963440
def w105 : Nat := 47862471312673450
def w106 : Nat := 18374966859414896640
def w107 : Nat := 18158794077250846464
def w108 : Nat := 216172782164115456
def w109 : Nat := 18446744073642442752
def w110 : Nat := 768438411859724970
def w111 : Nat := 864707621330882304
def w112 : Nat := 1085350949055099120
def w113 : Nat := 14757451334060670924
def w114 : Nat := 251662080
def w115 : Nat := 3684544975424594466
def w116 : Nat := 57421771435671756
def w117 : Nat := 14757394382794312704
def w118 : Nat := 225176545447116
def w119 : Nat := 18350667283068267178
def w120 : Nat := 14757395259776105724
def w121 : Nat := 18374702976624234240
def w122 : Nat := 18374966855388368640
def w123 : Nat := 18215934597048041472
def w124 : Nat := 18229670572478745804
def w125 : Nat := 868068828377776128
def w126 : Nat := 17294086456098880170
def w127 : Nat := 18229723555178741760
def w128 : Nat := 17361641481390059760
def w129 : Nat := 17361641481122611200
def w130 : Nat := 17365880158845665280
def w131 : Nat := 287948901242044416
def w132 : Nat := 4205509290
def w133 : Nat := 18446744069414646000
def w134 : Nat := 17365863605790044400
def w135 : Nat := 18446744073708564720
def w136 : Nat := 18379188984066604800
def w137 : Nat := 3746994886532923392
def w138 : Nat := 17577817561837401072
def w139 : Nat := 18446726485818470400
def w140 : Nat := 4042260480
def w141 : Nat := 18446742978492890880
def w142 : Nat := 6148820867675914240
def w143 : Nat := 192153581282568874
def w144 : Nat := 1085102592318508800
def w145 : Nat := 1148418936039014640
def w146 : Nat := 3675217672255110912
def w147 : Nat := 17510262536618963712
def w148 : Nat := 11577253441925982890
def w149 : Nat := 15790320
def w150 : Nat := 14699960293392433152
def w151 : Nat := 14757395258954219520
def w152 : Nat := 18216159773593488588
def w153 : Nat := 13889326430589865164
def w154 : Nat := 18226345803934399728
def w155 : Nat := 18446744073642507264
def w156 : Nat := 18446744072837201664
def w157 : Nat := 18226067696211984384
def w158 : Nat := 288230371856744448
def w159 : Nat := 3743336746938728688
def w160 : Nat := 18230289820863627264
def w161 : Nat := 3689292523839418608
def w162 : Nat := 18374686483965604080
def w163 : Nat := 1148435428713435120
def w164 : Nat := 922126094231669964
def w165 : Nat := 18374966859414958080
def w166 : Nat := 864691128656461824
def w167 : Nat := 72057589758750960
def w168 : Nat := 3689292520602206208
def w169 : Nat := 17216961135462248174
def w170 : Nat := 723401728380766730
def w171 : Nat := 18229710309516177648
def w172 : Nat := 17216886076613765802
def w173 : Nat := 3684788551609941930
def w174 : Nat := 66991774617174186
def w175 : Nat := 18446650250148948650
def w176 : Nat := 18226068727004135664
def w177 : Nat := 283727807382552816
def w178 : Nat := 17361641477096140800
def w179 : Nat := 277076930264064
def w180 : Nat := 18229445395916783616
def w181 : Nat := 17577549349719638016
def w182 : Nat := 1152657617772871680
def w183 : Nat := 3722975689963121322
def w184 : Nat := 3742492322008400112
def w185 : Nat := 1081127793611304960
def w186 : Nat := 18446744073703979690
def w187 : Nat := 14757170083230646272
def w188 : Nat := 280379507408880
def w189 : Nat := 4293980400
def w190 : Nat := 4042326000
def w191 : Nat := 178916010
def w192 : Nat := 18085043209519168250
def w193 : Nat := 18230554734446506224
def w194 : Nat := 18422818335527467690
def w195 : Nat := 14738179901698377864
def w196 : Nat := 3688501078391795760
def w197 : Nat := 16492674420480
def w198 : Nat := 18442520853841248000
def w199 : Nat := 4222124651642880
def w200 : Nat := 18446462603027804400
def w201 : Nat := 18446744069430374640
def w202 : Nat := 18422818335611333290
def w203 : Nat := 1152921500311879680
def w204 : Nat := 18446744073456845040
def w205 : Nat := 17361641481138339840
def w206 : Nat := 18432387754677305088
def w207 : Nat := 47851476196393130
def w208 : Nat := 1085102592581348010
def w209 : Nat := 3746994886544108202
def w210 : Nat := 17578658688220262400
def w211 : Nat := 18162168529976884236
def w212 : Nat := 18446744070762025040
def w213 : Nat := 18446744070840647680
def w214 : Nat := 17361641477111869680
def w215 : Nat := 18442521884633395440
def w216 : Nat := 18134582461834394282
def w217 : Nat := 18446744073491509248
def w218 : Nat := 16909603362904406698
def w219 : Nat := 18446744072635871232
def w220 : Nat := 48126354103401130
def w221 : Nat := 11143850
def w222 : Nat := 3746770586160857088
def w223 : Nat := 18229723555178806272
def w224 : Nat := 14699973488337288192
def w225 : Nat := 868085372591804172
def w226 : Nat := 1085086035487948800
def w227 : Nat := 5787213827046133840
def w228 : Nat := 6124895494649937920
def w229 : Nat := 13835321941294116864
def w230 : Nat := 281406257299440
def w231 : Nat := 3422617344
def w232 : Nat := 3688448095675219968
def w233 : Nat := 18158738002157816832
def w234 : Nat := 18446463697991762160
def w235 : Nat := 1148682818829742320
def w236 : Nat := 17294086455919968000
def w237 : Nat := 922337200464252108
def w238 : Nat := 768614333720210090
def w239 : Nat := 1085102528146640640
def w240 : Nat := 14771525306237779968
def w241 : Nat := 17294087486712115440
def w242 : Nat := 18446479095702163200
def w243 : Nat := 1085086035471237120
def w244 : Nat := 9838263505978427528
def w245 : Nat := 12297641735351828480
def w246 : Nat := 6124988953138320640
def w247 : Nat := 18389041707765399552
def w248 : Nat := 18429010931129319372
def w249 : Nat := 14703351187253283840
def w250 : Nat := 18378344559136276224
def w251 : Nat := 14738254668489084040
def w252 : Nat := 14754017507706719424
def w253 : Nat := 18422537230001766400
def w254 : Nat := 12297922840961417130
def w255 : Nat := 17361641477096079360
def w256 : Nat := 1085102592318504960
def w257 : Nat := 283991690173280496
def w258 : Nat := 263882790727680
def w259 : Nat := 1085102595265702570
def w260 : Nat := 17294086455931108010
def w261 : Nat := 17578658688216920064
def w262 : Nat := 14700029563446034416
def w263 : Nat := 71793706963438250
def w264 : Nat := 3674937300026978544
def w265 : Nat := 18229445395930152960
def w266 : Nat := 287949932034195696
def w267 : Nat := 17721929451411927280
def w268 : Nat := 18161904647186156556
def w269 : Nat := 216439963489727232
def w270 : Nat := 624323223750314666
def w271 : Nat := 936484835407429632
def w272 : Nat := 18446480190902108160
def w273 : Nat := 18374950366751685290
def w274 : Nat := 3688448301833650224
def w275 : Nat := 11793426224090098346
def w276 : Nat := 17582052941009780736
def w277 : Nat := 3722852544660781738
def w278 : Nat := 3746783780300402688
def w279 : Nat := 17578393774649966592
def w280 : Nat := 3684544975433542314
def w281 : Nat := 868349255382531852
def w282 : Nat := 14771806776913996458
def w283 : Nat := 3674937296801147562
def w284 : Nat := 3727779529279318698
def w285 : Nat := 17578661999636643840
def w286 : Nat := 3689348814749739690
def w287 : Nat := 17510275730758500096
def w288 : Nat := 4092850416
def w289 : Nat := 3689348813933249280
def w290 : Nat := 18446744069666307840
def w291 : Nat := 18446727516593909760
def w292 : Nat := 18446744073692778240
def w293 : Nat := 18446744073441181440
def w294 : Nat := 3689348813933445120
def w295 : Nat := 17361658038221602560
def w296 : Nat := 4042260720
def w297 : Nat := 18229723555192175820
def w298 : Nat := 18446727516610621440
def w299 : Nat := 18446739679958006784
def w300 : Nat := 4227922944
def w301 : Nat := 18445898553562562304
def w302 : Nat := 18446744073658957824
def w303 : Nat := 18229723555195256832
def w304 : Nat := 68399450148765936
def w305 : Nat := 868085385475919616
def w306 : Nat := 3526319539844284656
def w307 : Nat := 18085043209513925290
def w308 : Nat := 18446744073620073130
def w309 : Nat := 178956970
def w310 : Nat := 72057589743022080
def w311 : Nat := 17365862574997893120
def w312 : Nat := 1152641060690657520
def w313 : Nat := 18379172491392184320
def w314 : Nat := 14754004313567183040
def w315 : Nat := 17294086456171622400
def w316 : Nat := 864704322795998208
def w317 : Nat := 18446744072361781930
def w318 : Nat := 2695539370
def w319 : Nat := 14757395255732994048
def w320 : Nat := 3689348813933248512
def w321 : Nat := 216228857257145088
def w322 : Nat := 18374966855388430080
def w323 : Nat := 14757395258954268672
def w324 : Nat := 3689348814738567168
def w325 : Nat := 18374966855136768000
def w326 : Nat := 18216215848686518220
def w327 : Nat := 18374966859163303680
def w328 : Nat := 280375716806400
def w329 : Nat := 280379491680000
def w330 : Nat := 1152921500563537920
def w331 : Nat := 17365880162872197120
def w332 : Nat := 14757395258963167368
def w333 : Nat := 3689348814740791842
def w334 : Nat := 17578661999652434160
def w335 : Nat := 14699973487531982592
def w336 : Nat := 18085043209513904810
def w337 : Nat := 12659530246663088810
def w338 : Nat := 18374966855136728320
def w339 : Nat := 1080880407521529600
def w340 : Nat := 12659524727630113450
def w341 : Nat := 3674993371882979328
def w342 : Nat := 18446463633819894000
def w343 : Nat := 71777149870080240
def w344 : Nat := 281470681808640
def w345 : Nat := 4026593280
def w346 : Nat := 268369920
def w347 : Nat := 18446462602759372800
def w348 : Nat := 3675781721720291328
def w349 : Nat := 251658240
def w350 : Nat := 4278251520
def w351 : Nat := 18374686483698155520
def w352 : Nat := 18446744073456910320
def w353 : Nat := 18446744073709547760
def w354 : Nat := 281470681805040
def w355 : Nat := 18374686479923281920
def w356 : Nat := 18229726853730205692
def w357 : Nat := 217020518514033408
def w358 : Nat := 17361376567556505600
def w359 : Nat := 18446727516609638640
def w360 : Nat := 17506321826814554866
def w361 : Nat := 12731870419501494448
def w362 : Nat := 16927600444109941482
def w363 : Nat := 4919131752989213764
def w364 : Nat := 13889313184910721216
def w365 : Nat := 3472328296227680304
def w366 : Nat := 11574427654092267680
def w367 : Nat := 2459565876494606882
def w368 : Nat := 12295014589755599520
def w369 : Nat := 14973571339666640844
def w370 : Nat := 18432388630850633676
def w371 : Nat := 18374399485645093626
def w372 : Nat := 18446463479201071308
def w373 : Nat := 18441958634032136106
def w374 : Nat := 54044071714357452
def w375 : Nat := 3602876266761420
def w376 : Nat := 17216960843404471978
def w377 : Nat := 2459566460610159274
def w378 : Nat := 868082022517312512
def w379 : Nat := 18398892232440938240
def w380 : Nat := 17197820544983690922
def w381 : Nat := 17361654726817545468
def w382 : Nat := 57646071807790284
def w383 : Nat := 1085102595181816490
def w384 : Nat := 288230371918260906
def w385 : Nat := 18158513701796883114
def w386 : Nat := 1085102592581307050
def w387 : Nat := 864955011447189504
def w388 : Nat := 217017207097589760
def w389 : Nat := 3689345503322124336
def w390 : Nat := 3689345503322124288
def w391 : Nat := 864968205586725888
def w392 : Nat := 216436664954843136
def w393 : Nat := 18229458641612442636
def w394 : Nat := 11597033956761989360
def w395 : Nat := 18374873400926579200
def w396 : Nat := 216437695746994416
def w397 : Nat := 217298677775990784
def w398 : Nat := 264211175337274026
def w399 : Nat := 288230371907076096
def w400 : Nat := 3742545098566545648
def w401 : Nat := 17294086456182766250
def w402 : Nat := 14767568095169016048
def w403 : Nat := 3742756204799127792
def w404 : Nat := 17509995355293351936
def w405 : Nat := 18162171776972160768
def w406 : Nat := 18374966859342215850
def w407 : Nat := 17510261437107335680
def w408 : Nat := 17510262536618962944
def w409 : Nat := 216454188421414896
def w410 : Nat := 18161891401507012608
def w411 : Nat := 18350759642045021866
def w412 : Nat := 6052930259571987456
def w413 : Nat := 18158790778715897856
def w414 : Nat := 287953294993588224
def w415 : Nat := 217298677776056064
def w416 : Nat := 18205986937392113832
def w417 : Nat := 217017207110959104
def w418 : Nat := 216176080699064064
def w419 : Nat := 17510260268876230896
def w420 : Nat := 18226348071677132544
def w421 : Nat := 14700029559403712256
def w422 : Nat := 17197839236681367466
def w423 : Nat := 4900009854208333056
def w424 : Nat := 3689292523826835456
def w425 : Nat := 14757451549869346560
def w426 : Nat := 3674937300011249664
def w427 : Nat := 18229726866614321136
def w428 : Nat := 17361641481133158560
def w429 : Nat := 18446650250059492010
def w430 : Nat := 12297923206033636010
def w431 : Nat := 229687085742687024
def w432 : Nat := 1128726382133250730
def w433 : Nat := 17365880162872258560
def w434 : Nat := 283731105917436912
def w435 : Nat := 17365615184881585920
def w436 : Nat := 1081128824403456240
def w437 : Nat := 868294004923223244
def w438 : Nat := 864915429028580352
def w439 : Nat := 868280759244079296
def w440 : Nat := 217070189811019824
def w441 : Nat := 17293839065803656960
def w442 : Nat := 14771790219820658928
def w443 : Nat := 14738250270442571912
def w444 : Nat := 3684562567610642978
def w445 : Nat := 4289395370
def w446 : Nat := 12297829383899118250
def w447 : Nat := 217282120677322992
def w448 : Nat := 3675202210372841712
def w449 : Nat := 217297582559592192
def w450 : Nat := 17298325073246027520
def w451 : Nat := 922112900092133580
def w452 : Nat := 281470934446320
def w453 : Nat := 14757451330826800908
def w454 : Nat := 18446462603022172160
def w455 : Nat := 17578379420869260018
def w456 : Nat := 14699992179229646080
def w457 : Nat := 17294091953478104320
def w458 : Nat := 18446744069666900490
def w459 : Nat := 4205488810
def w460 : Nat := 14700026264090115072
def w461 : Nat := 2947197610
def w462 : Nat := 18229445395933495296
def w463 : Nat := 3689330050028675618
def w464 : Nat := 17578658688232648944
def w465 : Nat := 18084954904986299050
def w466 : Nat := 17361641477348782320
def w467 : Nat := 70931694147600384
def w468 : Nat := 4244373504
def w469 : Nat := 18229722472863562752
def w470 : Nat := 18158791861047721212
def w471 : Nat := 17577605424812667648
def w472 : Nat := 868913253308104704
def w473 : Nat := 18443366309563727856
def w474 : Nat := 18446744073507434736
def w475 : Nat := 14754073788958179312
def w476 : Nat := 14757451553090633472
def w477 : Nat := 230528005979701248
def w478 : Nat := 18446744069682954240
def w479 : Nat := 18446744073709547520
def w480 : Nat := 281470681804800
def w481 : Nat := 18446462599001210880
def w482 : Nat := 1152657617789583360
def w483 : Nat := 17294086456188334080
def w484 : Nat := 1081145317077876720
def w485 : Nat := 18442256971050520320
def w486 : Nat := 18230514997409074380
def w487 : Nat := 18446744073457827840
def w488 : Nat := 4043243520
def w489 : Nat := 18446462598984499200
def w490 : Nat := 18446462602776084480
def w491 : Nat := 1080880403494993920
def w492 : Nat := 17365863670214492160
def w493 : Nat := 1080880407538241280
def w494 : Nat := 1080880403243339520
def w495 : Nat := 251723520
def w496 : Nat := 18374966859163238400
def w497 : Nat := 17361656943020670720
def w498 : Nat := 1085367506153045760
def w499 : Nat := 72041032660807920
def w500 : Nat := 18374966855136710400
def w501 : Nat := 3674940595324846848
def w502 : Nat := 4278193920
def w503 : Nat := 18374951397532692720
def w504 : Nat := 18446479160109960960
def w505 : Nat := 4026597120
def w506 : Nat := 18374966855388364800
def w507 : Nat := 1085366410937368320
def w508 : Nat := 71776119329587200
def w509 : Nat := 3674993371077673728
def w510 : Nat := 71776123104460800
def w511 : Nat := 3689292519797096448
def w512 : Nat := 4026531840
def w513 : Nat := 17339035178468679840
def w514 : Nat := 1083689698654292490
def w515 : Nat := 14770959040569474300
def w516 : Nat := 65280
def w517 : Nat := 217020505629328128
def w518 : Nat := 18229670778637176060
def w519 : Nat := 18230567980125650172
def w520 : Nat := 18446479160126672640
def w521 : Nat := 16557098929920
def w522 : Nat := 17361376567539793920
def w523 : Nat := 264913598607600
def w524 : Nat := 1080880403495059200
def w525 : Nat := 217020518514229248
def w526 : Nat := 18442521884381741040
def w527 : Nat := 17361640450346250240

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w5,w360]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w5,w169,w0],[w170,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w2,w361],[w362,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w169,w0],[w363,w2,w0],[w2,w364,w0],[w365,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [1,2,4,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,3,2]]
def s2_d_1 : List (List Nat) := [[w244,w366],[w170,w367]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w244,w2,w0],[w170,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [4896]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 3380566053639302890
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s4_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,2,0,4,3]]
def s4_d_4 : List (List Nat) := [[w2,w5,w8,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [2]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 1 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 1) (nx := s4_x_4) (decHints s4_P 8 [155216386528]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 787016043794795244
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(0,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,512,2048]
def s6_QM : List Nat := [1,2,16,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,1,0,4,5,3,6]]
def s6_d_3 : List (List Nat) := [[w368,w5,w0,w1],[w2,w369,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w2,w0,w1,w370],[w2,w5,w0,w1,w69],[w28,w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 8 [335745314]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 12 [28504912287374304]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 16918030148870662856
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s7_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12304021926451391168
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,128,512,2048,8192,32768]
def s8_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 9845019008500271264
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [32,128,2048,32768]
def s9_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12163282290579646668
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 12153187897660984320
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,17,21),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,4,2,3],false) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,4,2,3],false),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,4,[1,0,3,4],false),(868082074056920076,3,[0,3,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[10,15,19,21,23,27,29],[2,7,8,13,17,22,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1024,32768,524288,2097152,8388608,134217728,536870912]
def s11_QM : List Nat := [4,128,256,8192,131072,4194304,33554432,67108864,268435456,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 5 5 1023 7 10 1024 (ofL [1127000493261825,1]) (ofL [1152921504606846975,1023]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[5,0,1,2,4,3,6]]
def s11_d_3 : List (List Nat) := [[w10,w245,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w245,w5,w0,w1,w4],[w10,w2,w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 2 [0]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 2 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 2) (nx := s11_x_4) (decHints s11_P 12 [110102647541777]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 200976200024851146
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,64,128,512]
def s12_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1,3]]
def s12_d_3 : List (List Nat) := [[w170,w5,w0,w1],[w116,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [12816]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 786453085251308266
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,512,2048]
def s13_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12609145457021333244
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,256,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,3,1]]
def s14_d_3 : List (List Nat) := [[w246,w5,w0,w1],[w2,w0,w11,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [12816]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12948046500200494
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32]
def s15_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 202102117111825102
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,64,128,512]
def s16_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 13227322453720622
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (281470681808895,5,[3,0,1,2],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,5,[1,3,2,4],false),(3689348814741910323,4,[0,2,3,4],false),(4919131752989213764,3,[4,2,3],true),(281470681808895,5,[3,0,1,2],false),(18446462603027742720,4,[0,1,2,3],false),(17361641481138401520,4,[0,3,1,4],false),(1095216660735,3,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,1,2)]),(4,[]),(3,[]),(3,[(3,0,3)]),(0,[(2,1,3)]),(5,[]),(6,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[5,9,10,12,17,18,19,21],[4,6,8,20,23,25,26,28,29])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [32,512,1024,4096,131072,262144,524288,2097152]
def s17_QM : List Nat := [16,64,256,1048576,8388608,33554432,67108864,268435456,536870912]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 10 10 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,5,1,2,10,8,3,4,6,7,9,11,12]]
def s17_d_4 : List (List Nat) := [[w10,w5,w169,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 1 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w5,w169,w0,w1,w4],[w40,w2,w5,w0,w1,w4],[w10,w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 1) (nx := s17_x_4) (decHints s17_P 15 [666840708067570176]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 3 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 3) (nx := s17_x_5) (decHints s17_P 23 [16227087599088305152,19472866915745]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 3092331279373970154
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s18_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 1076077659394342638
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,2,5,9,12],[0,4,8,16,28,29])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,32,512,4096]
def s19_QM : List Nat := [1,16,256,65536,268435456,536870912]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 5 6 64 17043521 1073741823 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 215613122155512574
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,512]
def s20_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 264027556895392682
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,128,256,512]
def s21_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 2871898602615802
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[3,4,2,1],true),(6148914691236517205,4,[2,3,1,4],false),(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,4,3],false),(14355442858917939,3,[0,2,4],false),(1085102592571150095,4,[0,1,4,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,4,7,8,13,19],[0,10,15,18,20,23,24,27])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,16,128,256,8192,524288]
def s22_QM : List Nat := [1,1024,32768,262144,1048576,8388608,16777216,134217728]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 6 6 255 6 8 256 1103823438081 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4,5]]
def s22_d_5 : List (List Nat) := [[w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 10 [361367736336]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 1152376138517843966
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s23_QM : List Nat := [1,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [2784]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 202379383020650234
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (71777214294589695,5,[1,0,2,4],false) := mkSlice (w := 0) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(868082074056920076,4,[0,3,4],false),(14355442858917939,3,[0,2,4],false),(4919131752989213764,4,[2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(71777214294589695,5,[1,0,2,4],false),(12297829382473034410,4,[4,3,2,1],true),(12297641735351828480,3,[3,2,1],true),(1080880403494997760,3,[0,1,4],false),(18446462603027742720,4,[0,1,2,3],false),(6148914691236517205,6,[1,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(0,[]),(3,[]),(4,[]),(5,[(3,0,3)]),(6,[]),(2,[(1,0,2)]),(7,[]),(8,[]),(9,[]),(5,[]),(10,[]),(11,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,6,10,11,13,14,17,18,19,22,23,25],[0,2,8,16,20,21,24,27,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,64,1024,2048,8192,16384,131072,262144,524288,4194304,8388608,33554432]
def s24_QM : List Nat := [1,4,256,65536,1048576,2097152,16777216,134217728,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 15 15 1023 14 10 1024 (ofL [1127000493261825,1127000493261825,1025]) (ofL [1152921504606846975,1152921504606846975,1048575]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[5,12,3,2,4,13,14,1,10,11,7,15,9,0,6,16],[17,18,19,20,21,8]]
def s24_d_4 : List (List Nat) := [[w5,w171,w371,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [43]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w2,w50,w35,w0,w4],[w2,w5,w0,w1,w247,w4],[w116,w2,w5,w0,w4,w372],[w116,w2,w5,w0,w247,w4],[w5,w172,w0,w1,w4],[w2,w5,w171,w1,w4],[w2,w117,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 1) (nx := s24_x_4) (decHints s24_P 41 [11108534673618743,804916403143457570,10698151499108836011,4]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 7 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w2,w50,w5,w0,w4],[w116,w2,w5,w0,w1,w4],[w116,w2,w5,w0,w4],[w2,w35,w5,w0,w1,w4],[w118,w2,w5,w0,w1,w4],[w2,w5,w0,w1,w4,w141],[w75,w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 7) (nx := s24_x_5) (decHints s24_P 205 [1157511081747153889,3697985387536507006,3624070864479346709,1306325371479659313,6575785424892150081,2441036975547745972,239631649562567392,4712492041146241827,2346903220567146516,91222229359342418,11926009138771919648,7232851647784239525,19609038598967576,4904781188360980583,70673]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 7 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 7) (nx := s24_x_6) (decHints s24_P 23 [5404514297011594213,1779307096261963867,155]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 182398568089780872
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s1_B s1_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,128,512]
def s25_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8191 3 13 8192 67117057 549755813887 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2016]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 283168147373949934
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,256,512]
def s26_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 13172879448263850
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,18,22),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (16557098929935,3,[1,0,3],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (264913582878960,3,[1,0,3],false) := mkSlice (w := 4) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (57421771435671756,3,[0,4,2],false) := mkSlice (w := 2) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (11574427654092267680,3,[4,3,1],true) := mkSlice (w := 5) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (1085102592571150095,6,[1,0,4,3],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(4919131752989213764,4,[3,2,4],false),(16557098929935,3,[1,0,3],false),(264913582878960,3,[1,0,3],false),(57421771435671756,3,[0,4,2],false),(361700864190383365,4,[1,3,4],false),(11574427654092267680,3,[4,3,1],true),(868082074056920076,4,[0,3,4],false),(12297829382473034410,4,[4,3,2,1],true),(71776119077928960,3,[0,1,2],false),(71777214294589695,4,[0,1,4,2],false),(17361641481138401520,5,[0,1,3,4],false),(6148914691236517205,5,[1,3,2,4],false),(14757395258967641292,5,[0,3,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(1085102592571150095,6,[1,0,4,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,1,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(1,0,1)]),(7,[]),(8,[]),(9,[]),(10,[(2,0,2)]),(11,[]),(10,[]),(6,[]),(12,[]),(13,[]),(14,[]),(14,[(1,2,3),(0,4,0)]),(14,[(1,1,3)]),(14,[(1,2,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,7,10,11,14,15,17,18,19,21],[2,4,6,8,13,16,20,22,23,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,128,1024,2048,16384,32768,131072,262144,524288,2097152]
def s27_QM : List Nat := [4,16,64,256,8192,65536,1048576,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 21 21 32767 11 15 32768 (ofL [35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,15,14,13,12,10,9,4,17,2,5,16,6,8,3,1],[23,25,26,30,21,22,24,27,36,39,28,29,32,33,34,19],[31,35,37,40,7,38,41,45,46,42,43,18,44,48,11,47],[49,50,51,52,53,54,20,55,56,57]]
def s27_d_3 : List (List Nat) := [[w20,w173,w5,w1],[w153,w35,w1,w86],[w125,w173,w5,w1],[w5,w86,w248,w4],[w174,w50,w35,w0],[w2,w249,w35,w1],[w2,w50,w35,w250],[w174,w117,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 8 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w251,w35,w0,w1,w86],[w173,w5,w0,w1,w4],[w20,w35,w5,w1,w86],[w125,w35,w5,w1,w86],[w35,w5,w0,w1,w373],[w173,w35,w5,w0,w1],[w153,w5,w1,w86,w4],[w64,w2,w117,w1,w4],[w50,w35,w172,w0,w1],[w2,w35,w117,w0,w1],[w125,w2,w50,w35,w1],[w2,w50,w35,w0,w206],[w374,w2,w5,w1,w4],[w116,w2,w153,w1,w4],[w174,w5,w0,w1,w4],[w2,w153,w35,w1],[w2,w35,w5,w1,w136],[w174,w35,w5,w0,w1],[w2,w35,w5,w1,w250],[w2,w252,w35,w1],[w375,w2,w5,w1,w4],[w2,w5,w1,w248,w4],[w2,w249,w5,w1,w4],[w117,w376,w0,w1,w4],[w377,w117,w0,w1,w4],[w378,w2,w117,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 8) (nx := s27_x_3) (decHints s27_P 33 [13525916869461719472,12364996735640516282,8591526117019188043,1080112682811]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 26 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w64,w5,w1,w86,w4],[w251,w5,w0,w1,w86,w4],[w35,w5,w0,w1,w86,w4],[w35,w5,w0,w1,w86],[w118,w5,w0,w1,w86],[w5,w1,w86,w69,w4],[w20,w5,w1,w86,w4],[w5,w0,w1,w253,w86,w4],[w207,w5,w1,w69,w4],[w207,w20,w5,w1,w4],[w2,w5,w0,w1,w379,w4],[w64,w2,w5,w1,w4,w141],[w5,w380,w0,w1,w4],[w2,w50,w35,w0,w1],[w118,w116,w2,w0,w1],[w116,w20,w2,w5,w1,w4],[w5,w172,w0,w1,w4],[w2,w5,w0,w1,w206,w4],[w118,w2,w35,w0,w1],[w20,w2,w35,w5,w1],[w2,w35,w5,w0,w1,w141],[w35,w5,w172,w0,w1],[w125,w2,w35,w5,w1],[w2,w35,w5,w0,w1,w206],[w2,w35,w5,w1,w69],[w118,w20,w2,w5,w1],[w118,w2,w5,w381,w1],[w118,w2,w5,w1,w69],[w2,w252,w5,w1,w4],[w2,w5,w1,w58,w4],[w2,w153,w5,w1,w4],[w2,w5,w1,w136,w4],[w5,w0,w1,w12,w4],[w382,w2,w0,w1,w4],[w2,w117,w5,w0,w1,w4],[w2,w117,w0,w1,w4],[w254,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 26) (nx := s27_x_4) (decHints s27_P 411 [1958504785282971402,7330108306987131035,698181120675264960,8606379396422828151,12805456294990796544,16265495916828126385,1992391393832031648,3126822737937845053,6142983422105235892,13308137379928764854,7598266485015908976,14062208391570728802,486638013357798338,9490785645807374768,10522107959025799443,14822070000640211862,1779592603413223831,13330866044319863730,15792191611355186867,7720791080257034731,8578859364675951712,2937387265123660347,2453162304668306238,8603603404442445410,2997289826169053810,14491206351474932519,5461488811217815195,13340720386987060275,11039281198022418989,16664474849408825224,942242068705123921,15856442889888041979,8376896564972882827,758956209947]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 37 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w2,w5,w0,w1,w86,w4],[w5,w0,w1,w86,w4],[w207,w5,w0,w1,w4],[w246,w2,w5,w0,w1,w4],[w2,w5,w0,w1,w4,w175],[w142,w2,w5,w0,w1,w4],[w64,w2,w5,w1,w4],[w2,w50,w5,w0,w1,w4],[w116,w2,w5,w0,w1,w4],[w2,w35,w5,w0,w1,w4],[w2,w35,w5,w0,w1],[w118,w2,w5,w0,w1,w4],[w118,w2,w5,w0,w1],[w2,w5,w1,w69,w4],[w20,w2,w5,w1,w4],[w2,w5,w0,w6,w1,w4],[w2,w5,w0,w1,w4,w141],[w10,w2,w5,w0,w1,w4],[w75,w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 37) (nx := s27_x_5) (decHints s27_P 679 [3117250587178304516,1945572699932410548,12732442798702429066,12323824444516617378,1990709098502095536,13027255257847351931,13814323826936978337,1143947586112334690,3127017165541132960,9845769472287245508,16160088956166941508,4805873151791311441,12108959056326221867,12990117640275703864,3124420084068585538,1954003972863996997,6787544249788472234,14374950015518907922,360358625707047793,13047359280235681024,2670982441671203152,9455088074041066594,5841169199626500369,8975759484910330849,4071835373550633988,2167953348765254457,13580826013779225355,12961392781656064151,15505825218981593099,3225177534413805457,2536383664007152674,1230292355795084680,13885972457630403350,2458597189099391869,16149370651431543373,3252186928644097715,911892862451491362,15215170666702183989,9836474438487055925,15219874136046417253,12806578875807576888,15791339520552307628,10426036743520291986,6302034188042064564,6356048533305782609,7300534648958440760,15040828461691448134,821362334623453372,5815608041382393867,5962434632678947083,6163267570048767300,795823266898202805,10813587093423437141,10837156798271820680,50959450235431227]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 19 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 19) (nx := s27_x_6) (decHints s27_P 40 [13093278699986879508,2285800142876732235,14447877578717442316,66336271784238723]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 264285942127980202
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,24,28),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,6,[0,3,1,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[1,3,10,13,14,21,24,25],[0,2,8,12,20,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,1024,8192,16384,2097152,16777216,33554432]
def s28_QM : List Nat := [1,4,256,4096,1048576,67108864,134217728,268435456,536870912]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [135136]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 4502491526856446
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s29_B s26_B s26_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[1,2,4,9,10,11,12,16,19],[0,8,20,23,24,27])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,16,512,1024,2048,4096,65536,524288]
def s29_QM : List Nat := [1,256,1048576,8388608,16777216,134217728]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 9 6 64 285942833483841 18014398509481983 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [3808]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 220675346715572906
def s30_R : List Nat := [0,1,2,3,4,5]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,8,12),(3,4,12),(4,8,24),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1224997790627664128,4,[5,2,4],false) := mkSlice (w := 8) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (1426085120,4,[2,1,4],false) := mkSlice (w := 8) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (858993459,6,[0,3,2,4],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (1229782938247303441,6,[3,5,4,2],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (12297829382473034410,6,[4,2,1,5,3],true) := mkSlice (w := 1) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (14757395258967641292,7,[0,5,2,3,4],false) := mkSlice (w := 2) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (1085102592571150095,5,[0,5,3,4,1],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (18446462603027742720,6,[0,1,5,3,2],false) := mkSlice (w := 16) s30_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (3689348814741910323,8,[0,3,5,4,2],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (6148914691236517205,8,[5,3,1,2,4],false) := mkSlice (w := 0) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (4294967295,7,[0,2,1,3,4],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (18374966859414961920,6,[0,5,2,1,4],false) := mkSlice (w := 8) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(1224997790627664128,4,[5,2,4],false),(1426085120,4,[2,1,4],false),(855651072,4,[0,2,4],false),(286331153,4,[3,2,4],false),(858993459,6,[0,3,2,4],false),(1229782938247303441,6,[3,5,4,2],false),(12297829382473034410,6,[4,2,1,5,3],true),(14757395258967641292,7,[0,5,2,3,4],false),(1085102592571150095,5,[0,5,3,4,1],false),(18446462603027742720,6,[0,1,5,3,2],false),(3689348814741910323,8,[0,3,5,4,2],false),(6148914691236517205,8,[5,3,1,2,4],false),(4294967295,7,[0,2,1,3,4],false),(18374966859414961920,6,[0,5,2,1,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(1,[(3,1,2)]),(2,[]),(2,[(1,0,1)]),(3,[(0,0,2)]),(0,[(1,0,2)]),(4,[]),(4,[(0,2,3),(1,2,3)]),(4,[(1,2,3),(0,4,1)]),(5,[]),(6,[(1,1,2),(0,5,4)]),(7,[(1,0,1),(2,1,3)]),(6,[(1,1,2),(0,5,0)]),(8,[(1,0,1)]),(4,[(3,2,3)]),(3,[]),(1,[]),(8,[(0,2,3),(1,0,1)]),(9,[(1,1,4)]),(8,[(0,2,3)]),(7,[(0,3,4),(1,5,2)]),(10,[(1,3,4),(0,5,1)]),(7,[(0,3,4),(1,5,0)]),(7,[(0,3,4),(3,5,2)]),(7,[(0,3,4),(1,5,1)]),(10,[]),(7,[(0,3,4)]),(7,[(2,2,3),(0,3,4)]),(7,[(2,3,4),(0,3,4)]),(7,[(0,3,4),(3,5,0)]),(7,[(0,3,4),(3,5,1)]),(2,[(1,0,2)]),(7,[(0,2,3),(0,3,4)]),(7,[]),(9,[(0,1,3),(1,2,3)]),(9,[(0,1,3)]),(9,[(2,0,3)]),(7,[(1,2,4),(0,5,3)]),(9,[(2,2,3)]),(9,[(1,2,3)]),(9,[(1,0,3)]),(9,[(3,1,3)]),(6,[(1,3,4),(0,5,1)]),(5,[(1,2,3),(0,4,0)]),(7,[(1,2,3),(0,5,4)]),(6,[(0,1,3)]),(6,[(1,1,2)]),(4,[(2,2,3)]),(4,[(1,2,3)]),(7,[(1,0,1)]),(4,[(0,2,3)]),(7,[(3,1,2),(1,0,1)]),(5,[(0,2,3)]),(7,[(0,3,4),(1,0,1)]),(7,[(2,3,4),(1,0,1)]),(7,[(1,0,1),(1,1,3)]),(5,[(1,2,3)]),(6,[(2,0,2)]),(9,[(1,0,2)]),(11,[]),(12,[]),(6,[]),(11,[(0,1,3),(1,5,0)]),(12,[(3,1,4)]),(12,[(1,1,4),(0,5,3)]),(11,[(1,3,4),(0,5,1)]),(12,[(1,1,4)]),(6,[(2,1,3)]),(11,[(0,1,4),(1,5,0)]),(6,[(0,0,4)]),(8,[]),(10,[(0,1,4),(1,5,0)]),(7,[(0,2,3),(1,5,0)]),(10,[(0,1,4),(1,5,2)]),(7,[(0,2,3),(1,5,1)]),(10,[(0,1,4),(0,1,3)]),(10,[(1,3,4)]),(10,[(0,1,3),(1,5,4)]),(10,[(3,3,4)]),(7,[(3,2,3)]),(7,[(2,2,3)]),(10,[(0,3,4)]),(10,[(0,3,4),(0,5,1)]),(7,[(2,2,3),(3,5,4)]),(10,[(2,1,4),(0,1,4)]),(10,[(3,3,4),(0,5,1)]),(10,[(3,3,4),(0,1,3)]),(9,[(2,1,4)]),(7,[(3,2,4)]),(7,[(2,2,4)]),(10,[(0,3,4),(0,1,3)]),(10,[(2,3,4)]),(10,[(2,3,4),(0,3,4)]),(7,[(2,3,4)]),(7,[(3,3,4)]),(7,[(0,1,3)]),(7,[(1,3,4)]),(7,[(2,1,3)]),(7,[(0,1,4)]),(7,[(2,1,4)]),(11,[(1,2,3),(0,1,4)]),(10,[(0,1,3),(3,5,4)]),(10,[(0,1,3),(1,5,2)]),(10,[(0,1,3),(0,5,4)]),(7,[(1,1,3),(0,5,2)]),(7,[(1,1,3),(2,5,2)]),(7,[(1,1,3),(0,5,4)]),(7,[(3,1,4),(1,5,2)]),(7,[(3,1,4),(3,5,2)]),(7,[(0,2,4)]),(6,[(3,2,4)]),(13,[]),(10,[(0,1,3),(1,5,0)]),(11,[(0,1,4),(2,5,2)]),(7,[(0,2,3)]),(10,[(2,3,4),(1,3,4)]),(10,[(0,1,3),(1,3,4)]),(7,[(1,2,3)]),(10,[(2,1,3),(2,5,4)]),(7,[(2,1,2)]),(10,[(2,1,3),(1,5,4)]),(10,[(2,1,3),(0,3,4)]),(9,[(0,1,3),(1,5,4)]),(10,[(2,1,3),(2,3,4)]),(10,[(2,1,3),(0,1,3)]),(7,[(0,2,3),(3,5,1)]),(9,[]),(11,[(3,2,4),(0,1,4)]),(11,[(0,1,4),(0,1,3)]),(6,[(3,0,4)]),(11,[(3,3,4),(0,5,1)]),(11,[(0,1,4),(2,5,3)]),(10,[(2,1,4),(3,5,3)]),(10,[(2,1,4),(1,5,3)]),(11,[(0,3,4),(3,5,1)]),(5,[(2,2,3)]),(10,[(2,3,4),(3,5,1)]),(11,[(0,1,4),(0,5,3)]),(11,[(2,3,4)]),(11,[(3,3,4)]),(12,[(0,1,4)]),(11,[(0,3,4)]),(11,[(1,3,4)]),(12,[(2,1,4)]),(11,[(3,0,3)]),(11,[(0,1,3),(1,2,3)]),(10,[(2,1,4)]),(10,[(0,1,4)]),(11,[(2,1,3),(1,2,3)]),(11,[(0,3,4),(1,2,3)]),(11,[(1,2,3),(1,3,4)]),(7,[(1,2,4)]),(11,[(2,3,4),(1,2,3)]),(11,[(3,3,4),(1,2,3)]),(5,[(1,1,3)]),(11,[(1,2,3),(1,0,3)]),(7,[(1,1,2)]),(11,[(3,0,3),(1,2,3)]),(7,[(3,1,2)]),(11,[(1,2,3),(0,5,1)]),(11,[(1,2,3),(0,5,4)]),(10,[(2,1,3)]),(10,[(0,1,3)]),(11,[(2,1,4),(1,2,3)]),(7,[(1,1,3)]),(7,[(3,1,3)]),(7,[(1,1,4)]),(7,[(3,1,4)]),(11,[(2,1,2),(0,3,4)]),(11,[(2,1,2),(1,3,4)]),(11,[(2,3,4),(2,1,2)]),(11,[(3,3,4),(2,1,2)]),(11,[(2,1,2),(1,0,3)]),(11,[(3,2,4),(1,5,3)]),(11,[(3,2,4),(3,5,1)]),(11,[(3,2,4),(0,1,3)]),(11,[(2,1,3),(3,2,4)]),(11,[(3,2,4),(0,3,4)]),(11,[(3,3,4),(3,2,4)]),(11,[(3,2,4),(1,0,3)]),(11,[(3,0,3),(3,2,4)]),(11,[(2,1,4),(3,2,4)]),(11,[(0,1,3),(1,5,2)]),(11,[(2,1,3),(0,1,3)]),(11,[(0,1,3),(3,5,4)]),(11,[(0,1,3),(1,5,4)]),(10,[(0,1,4),(1,5,3)]),(10,[(0,1,4),(3,5,3)]),(11,[(3,3,4),(3,5,1)]),(11,[(0,1,3),(1,0,3)]),(11,[(0,1,4),(1,5,3)]),(11,[(2,1,3),(2,5,2)]),(10,[(0,1,3),(2,5,4)]),(11,[(2,1,3),(3,5,4)]),(11,[(2,1,3),(1,0,3)]),(11,[(0,3,4),(1,5,2)]),(10,[(0,3,4),(3,5,1)]),(11,[(3,3,4),(0,3,4)]),(11,[(0,3,4),(1,5,0)]),(11,[(0,3,4),(1,3,4)]),(10,[(0,3,4),(1,3,4)]),(11,[(0,3,4),(1,0,3)]),(11,[(0,1,4),(3,3,4)]),(11,[(0,3,4),(0,1,4)]),(11,[(2,1,4),(0,3,4)]),(11,[(1,3,4),(1,0,3)]),(11,[(1,3,4),(0,1,4)]),(11,[(1,3,4),(2,5,0)]),(11,[(2,3,4),(3,5,1)]),(10,[(3,3,4),(3,5,1)]),(11,[(2,3,4),(1,5,0)]),(10,[(3,3,4),(2,3,4)]),(11,[(2,3,4),(3,3,4)]),(11,[(2,3,4),(1,0,3)]),(11,[(2,3,4),(0,1,4)]),(11,[(3,3,4),(2,5,2)]),(11,[(3,3,4),(1,5,0)]),(11,[(3,3,4),(1,0,3)]),(10,[(2,3,4),(0,1,3)]),(11,[(2,1,4),(3,3,4)]),(11,[(0,1,4),(1,0,3)]),(11,[(2,1,4),(1,0,3)]),(11,[(1,0,3),(0,5,1)]),(11,[(1,0,3),(3,5,1)]),(11,[(1,0,3),(0,5,4)]),(11,[(1,0,3),(1,5,4)]),(11,[(1,0,3),(3,5,4)]),(11,[(1,0,3),(2,5,4)]),(11,[(3,0,3),(1,5,2)]),(11,[(0,1,4)]),(11,[(0,1,4),(3,5,3)]),(11,[(2,1,4),(0,1,4)]),(11,[(2,1,4),(1,5,3)]),(11,[(2,1,4),(3,5,3)]),(10,[(2,1,3),(3,5,4)]),(11,[(2,1,4),(1,5,2)]),(11,[(1,0,4),(0,5,3)]),(11,[(1,0,4),(2,5,3)]),(11,[(1,2,3)]),(11,[(2,1,2)]),(11,[(3,2,4)]),(11,[(0,1,3)]),(11,[(2,1,3)]),(11,[(1,0,3)]),(11,[(2,1,4)]),(11,[(1,0,4)]),(11,[(3,0,4)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,5,7,9,11,12,13,14,17,19,21,23,24,25,33,34,35,40,42,43,45,46,47,48,49,50,51,56,57],[2,4,6,8,10,16,18,20,22,26,27,28,29,30,31,37,38,39,52,53,55,58,59,60,61,62])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,32,128,512,2048,4096,8192,16384,131072,524288,2097152,8388608,16777216,33554432,8589934592,17179869184,34359738368,1099511627776,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936,144115188075855872]
def s30_QM : List Nat := [4,16,64,256,1024,65536,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648,137438953472,274877906944,549755813888,4503599627370496,9007199254740992,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 248 248 67108863 29 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,18014398777917444,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,288230380446679104,1125899923619840,4398046576640,256]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,17179869183]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,17,112,127,3,7,34,61,71,26,10,60,62,27,19,20],[16,25,94,42,23,59,40,50,92,103,21,64,69,76,33,82],[51,14,47,77,113,49,80,58,163,22,70,15,24,41,32,66],[140,141,2,31,88,89,65,78,79,115,131,142,38,162,13,36],[67,230,110,249,29,63,143,129,75,159,265,279,35,39,54,74],[114,139,157,1,251,28,52,73,102,107,138,147,168,248,252,259],[266,297,148,253,262,11,45,130,132,254,256,257,258,267,270,274],[277,144,250,255,260,261,268,271,295,101,106,191,4,263,264,269],[273,278,5,280,369,475,53,57,72,272,276,6,9,287,288,300],[301,308,321,322,333,373,389,400,418,434,637,108,118,1227,193,275],[281,282,284,285,293,298,299,306,311,314,316,324,336,337,358,359],[372,374,375,377,379,380,388,392,408,412,413,490,504,505,506,508],[522,645,48,95,744,128,152,161,165,8,286,290,303,304,307,309],[310,312,313,315,317,323,334,335,338,339,340,345,348,350,355,357],[361,363,365,371,376,383,385,396,397,399,403,417,429,431,432,433],[436,438,442,447,457,465,469,494,507,513,523,539,636,643,90,91],[111,747,751,902,160,166,174,245,283,291,294]]
def s30_d_2 : List (List Nat) := [[w383,w17,w15],[w2,w176,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 2 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w255,w17,w15,w9],[w2,w0,w176,w7],[w19,w256,w17,w15],[w0,w14,w97,w7],[w36,w48,w16,w3],[w48,w2,w16,w7],[w36,w61,w16,w3],[w2,w61,w16,w7],[w143,w48,w16,w3],[w48,w2,w16,w109],[w257,w2,w15,w3],[w48,w2,w45,w7],[w384,w0,w1,w7],[w0,w385,w1,w7],[w21,w0,w97,w7],[w177,w30,w6,w3],[w177,w2,w6,w18],[w258,w2,w45,w7],[w23,w94,w12,w3],[w23,w2,w94,w7],[w79,w5,w126,w6],[w259,w5,w8,w6],[w208,w5,w8,w6],[w79,w5,w260,w6],[w10,w2,w45,w37],[w10,w2,w154,w37],[w386,w5,w15,w4],[w387,w2,w0,w37],[w258,w2,w45,w37],[w10,w45,w12,w7],[w10,w45,w7,w33],[w10,w209,w0,w7],[w2,w176,w45,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 2) (nx := s30_x_2) (decHints s30_P 4 [996686361135]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 33 = s30_d_3.length := rfl
def s30_d_4_0 : List (List Nat) := [[w0,w14,w4,w83,w9],[w0,w17,w15,w3,w9],[w104,w0,w17,w1,w9],[w0,w17,w1,w70,w9],[w29,w0,w14,w6,w9],[w0,w14,w6,w9,w155],[w0,w14,w4,w9,w7],[w14,w6,w16,w3,w9],[w23,w14,w6,w3,w9],[w0,w14,w6,w9,w7],[w0,w14,w6,w3,w33],[w48,w0,w6,w3,w9],[w17,w1,w16,w3,w9],[w0,w17,w1,w9,w7],[w0,w17,w1,w95,w9],[w49,w17,w1,w4,w9],[w0,w127,w1,w4,w9],[w0,w61,w6,w3,w9],[w25,w1,w16,w3,w9],[w0,w25,w1,w9,w7],[w0,w25,w1,w3,w33],[w0,w127,w6,w1,w9],[w0,w61,w1,w95,w9],[w10,w178,w11,w1,w9],[w80,w49,w1,w4,w9],[w0,w57,w6,w3,w9],[w49,w38,w1,w4,w9],[w0,w261,w1,w4,w9],[w29,w72,w1,w4,w9],[w21,w0,w6,w9,w156],[w262,w0,w1,w4,w9],[w29,w21,w0,w6,w9],[w21,w0,w4,w9,w7],[w21,w0,w6,w9,w7],[w21,w0,w6,w3,w33],[w49,w210,w1,w4,w9],[w388,w49,w1,w4,w9],[w13,w49,w1,w4,w76],[w8,w52,w6,w3,w9],[w5,w49,w15,w4,w9],[w263,w5,w0,w4,w37],[w389,w49,w1,w4,w9],[w264,w0,w6,w1,w9],[w49,w265,w1,w4,w9],[w390,w49,w1,w4,w9],[w0,w30,w14,w6,w3],[w2,w0,w14,w6,w18],[w8,w0,w25,w12,w3],[w126,w0,w11,w6,w3],[w2,w0,w25,w15,w3],[w2,w8,w0,w25,w7],[w2,w157,w1,w16,w3],[w40,w2,w17,w15,w3],[w40,w2,w17,w16,w3],[w2,w0,w25,w81,w3],[w2,w0,w176,w6,w3],[w2,w0,w11,w81,w7],[w0,w211,w6,w12,w3],[w40,w0,w25,w12,w3],[w2,w211,w6,w16,w3],[w40,w2,w25,w16,w3],[w40,w2,w0,w25,w7],[w2,w0,w211,w6,w7],[w2,w0,w14,w4,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_0 : LevelN true s30_T 4 s30_d_4_0 := levelStep_fast (nl := 33) (nx := s30_x_3) (decHints s30_P 7 [16721726842932757039,0]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_1 : List (List Nat) := [[w2,w0,w17,w1,w32],[w391,w2,w0,w6,w3],[w266,w2,w0,w6,w3],[w2,w0,w14,w4,w37],[w19,w0,w17,w15,w3],[w48,w2,w0,w15,w3],[w2,w0,w17,w1,w37],[w0,w17,w15,w65,w3],[w105,w0,w17,w15,w3],[w2,w17,w15,w16,w3],[w2,w255,w17,w15,w3],[w256,w2,w17,w15,w3],[w392,w2,w0,w15,w3],[w2,w0,w17,w15,w37],[w98,w2,w0,w17,w15],[w0,w94,w65,w4,w3],[w2,w0,w94,w4,w37],[w2,w393,w1,w16,w3],[w19,w0,w14,w6,w27],[w45,w119,w1,w4,w3],[w2,w45,w1,w4,w109],[w2,w63,w25,w1,w3],[w179,w0,w14,w12,w3],[w179,w2,w0,w14,w7],[w10,w0,w14,w12,w3],[w10,w2,w0,w14,w7],[w23,w14,w12,w4,w3],[w0,w14,w12,w4,w7],[w31,w0,w14,w12,w4],[w73,w0,w14,w4,w3],[w36,w0,w14,w4,w7],[w0,w14,w97,w4,w3],[w19,w0,w14,w4,w7],[w23,w2,w14,w4,w7],[w0,w14,w4,w7,w33],[w77,w0,w14,w4,w7],[w2,w0,w14,w43,w7],[w2,w63,w14,w6,w3],[w2,w84,w14,w6,w3],[w2,w0,w14,w6,w212],[w14,w6,w12,w16,w3],[w23,w14,w6,w12,w3],[w0,w14,w6,w12,w7],[w31,w0,w14,w6,w12],[w73,w0,w14,w6,w3],[w36,w14,w6,w16,w3],[w36,w23,w14,w6,w3],[w36,w0,w14,w6,w7],[w2,w267,w14,w6,w3],[w394,w2,w14,w6,w3],[w2,w0,w14,w6,w213],[w0,w14,w6,w97,w3],[w19,w14,w6,w16,w3],[w19,w23,w14,w6,w3],[w19,w0,w14,w6,w7],[w0,w62,w14,w6,w3],[w2,w0,w14,w6,w46],[w23,w2,w14,w16,w3],[w2,w94,w6,w16,w3],[w177,w2,w6,w16,w3],[w2,w14,w6,w16,w7],[w31,w2,w14,w6,w16],[w23,w2,w14,w6,w7],[w23,w31,w2,w14,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_1 : LevelN true s30_T 4 s30_d_4_1 := levelStep_fast (nl := 33) (nx := s30_x_3) (decHints s30_P 5 [657404561721587519]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_2 : List (List Nat) := [[w44,w0,w14,w6,w3],[w2,w0,w14,w6,w32],[w0,w14,w6,w7,w33],[w77,w0,w14,w6,w7],[w85,w0,w14,w6,w3],[w2,w128,w14,w6,w3],[w2,w214,w14,w6,w3],[w0,w14,w43,w99,w3],[w48,w2,w0,w395,w3],[w19,w48,w0,w6,w3],[w48,w0,w1,w12,w3],[w48,w2,w1,w16,w3],[w48,w2,w0,w1,w7],[w48,w0,w6,w12,w3],[w36,w48,w0,w6,w3],[w48,w2,w6,w16,w3],[w23,w48,w2,w6,w3],[w48,w2,w0,w6,w7],[w31,w48,w2,w0,w6],[w48,w2,w0,w106,w3],[w48,w2,w63,w1,w3],[w17,w1,w12,w16,w3],[w23,w17,w1,w12,w3],[w0,w17,w1,w12,w7],[w31,w0,w17,w1,w12],[w73,w0,w17,w1,w3],[w36,w17,w1,w16,w3],[w36,w0,w17,w1,w7],[w0,w17,w97,w1,w3],[w19,w17,w1,w16,w3],[w19,w0,w17,w1,w7],[w2,w17,w1,w16,w7],[w31,w2,w17,w1,w16],[w396,w2,w1,w16,w3],[w23,w2,w17,w1,w7],[w0,w17,w1,w7,w33],[w77,w0,w17,w1,w7],[w2,w0,w180,w1,w7],[w397,w2,w0,w1,w7],[w2,w128,w17,w1,w3],[w144,w2,w17,w1,w3],[w2,w17,w1,w215,w3],[w10,w0,w25,w12,w3],[w0,w61,w6,w12,w3],[w0,w61,w1,w12,w3],[w10,w36,w11,w16,w3],[w10,w2,w11,w16,w7],[w2,w61,w6,w16,w3],[w2,w61,w1,w16,w3],[w23,w2,w61,w6,w3],[w10,w2,w0,w25,w7],[w2,w0,w61,w6,w7],[w0,w127,w1,w4,w33],[w2,w0,w61,w1,w7],[w31,w2,w0,w61,w6],[w36,w0,w61,w6,w3],[w19,w0,w61,w6,w3],[w25,w1,w12,w16,w3],[w23,w25,w1,w12,w3],[w0,w25,w1,w12,w7],[w31,w0,w25,w1,w12],[w25,w45,w1,w12,w3],[w48,w0,w25,w12,w3],[w398,w0,w1,w12,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_2 : LevelN true s30_T 4 s30_d_4_2 := levelStep_fast (nl := 33) (nx := s30_x_3) (decHints s30_P 16 [17883568665368066079,17619205647217405826,249555841466338]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_3 : List (List Nat) := [[w0,w25,w1,w12,w109],[w158,w0,w25,w1,w12],[w73,w0,w25,w1,w3],[w2,w268,w1,w16,w3],[w36,w25,w1,w16,w3],[w19,w25,w1,w16,w3],[w2,w25,w1,w16,w7],[w31,w2,w25,w1,w16],[w25,w119,w1,w16,w3],[w143,w25,w1,w16,w3],[w48,w2,w25,w16,w3],[w257,w2,w1,w16,w3],[w2,w25,w1,w16,w109],[w158,w2,w25,w1,w16],[w2,w25,w15,w16,w3],[w2,w45,w6,w15,w3],[w23,w269,w2,w6,w3],[w23,w2,w25,w1,w7],[w44,w0,w25,w1,w3],[w2,w0,w25,w1,w32],[w45,w119,w6,w1,w3],[w48,w0,w119,w6,w3],[w0,w25,w119,w1,w7],[w143,w48,w0,w6,w3],[w143,w0,w25,w1,w7],[w36,w0,w25,w1,w7],[w2,w267,w25,w1,w3],[w2,w0,w25,w1,w213],[w0,w25,w97,w1,w3],[w19,w0,w25,w1,w7],[w48,w2,w45,w6,w3],[w48,w2,w0,w6,w109],[w48,w158,w2,w0,w6],[w48,w2,w0,w25,w7],[w2,w45,w6,w1,w109],[w0,w25,w1,w7,w33],[w77,w0,w25,w1,w7],[w2,w25,w45,w1,w7],[w399,w2,w0,w1,w7],[w85,w0,w25,w1,w3],[w2,w128,w25,w1,w3],[w0,w11,w97,w1,w7],[w0,w127,w6,w1,w33],[w2,w63,w61,w1,w3],[w144,w2,w61,w1,w3],[w0,w180,w1,w99,w3],[w2,w0,w181,w15,w3],[w2,w0,w57,w58,w3],[w0,w57,w216,w6,w3],[w270,w0,w57,w6,w3],[w19,w0,w57,w6,w3],[w2,w0,w57,w6,w217],[w271,w2,w0,w57,w6],[w0,w57,w6,w12,w3],[w36,w0,w57,w6,w3],[w2,w0,w57,w6,w7],[w31,w2,w0,w57,w6],[w218,w72,w1,w4,w3],[w21,w218,w0,w6,w3],[w2,w72,w1,w4,w219],[w2,w21,w0,w6,w219],[w2,w72,w1,w4,w212],[w19,w72,w1,w4,w27],[w30,w72,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_3 : LevelN true s30_T 4 s30_d_4_3 := levelStep_fast (nl := 33) (nx := s30_x_3) (decHints s30_P 16 [17311822670463169327,4558486350515420947,10517083411124798192]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_4 : List (List Nat) := [[w2,w72,w1,w4,w18],[w21,w0,w30,w6,w3],[w2,w21,w0,w6,w18],[w19,w21,w0,w6,w27],[w21,w0,w12,w4,w7],[w36,w21,w0,w4,w7],[w19,w21,w0,w4,w7],[w21,w0,w4,w7,w33],[w77,w21,w0,w4,w7],[w2,w21,w0,w43,w7],[w2,w21,w0,w6,w212],[w21,w0,w6,w12,w7],[w31,w21,w0,w6,w12],[w73,w21,w0,w6,w3],[w36,w21,w0,w6,w7],[w2,w21,w0,w6,w213],[w21,w0,w6,w97,w3],[w19,w21,w0,w6,w7],[w21,w0,w62,w6,w3],[w2,w21,w0,w6,w46],[w44,w21,w0,w6,w3],[w2,w21,w0,w6,w32],[w21,w0,w6,w7,w33],[w77,w21,w0,w6,w7],[w85,w21,w0,w6,w3],[w21,w0,w43,w99,w3],[w71,w13,w0,w30,w6],[w13,w126,w0,w6,w3],[w159,w0,w6,w12,w3],[w159,w2,w0,w6,w7],[w13,w2,w0,w81,w7],[w13,w0,w97,w1,w7],[w30,w154,w1,w4,w18],[w5,w0,w30,w6,w272],[w71,w24,w0,w30,w6],[w71,w5,w0,w6,w65],[w220,w71,w5,w0,w6],[w0,w30,w94,w6,w3],[w8,w30,w45,w6,w3],[w0,w57,w30,w6,w3],[w8,w52,w30,w6,w3],[w145,w5,w30,w6,w3],[w182,w5,w0,w30,w6],[w126,w0,w59,w6,w3],[w5,w126,w0,w6,w18],[w2,w0,w94,w6,w18],[w2,w8,w45,w6,w18],[w2,w0,w57,w6,w18],[w2,w8,w52,w6,w18],[w145,w2,w5,w6,w18],[w154,w1,w4,w18,w76],[w71,w2,w0,w57,w6],[w71,w2,w8,w52,w6],[w5,w126,w0,w6,w27],[w400,w2,w8,w6,w3],[w0,w94,w12,w4,w3],[w2,w0,w94,w4,w7],[w2,w8,w45,w4,w7],[w0,w94,w6,w12,w3],[w8,w45,w6,w12,w3],[w183,w8,w0,w6,w3],[w23,w51,w8,w12,w3],[w8,w52,w6,w12,w3],[w5,w401,w0,w6,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_4 : LevelN true s30_T 4 s30_d_4_4 := levelStep_fast (nl := 33) (nx := s30_x_3) (decHints s30_P 13 [5733919257961625903,17362308407978038513,5436719]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_5 : List (List Nat) := [[w110,w0,w57,w6,w3],[w110,w8,w52,w6,w3],[w36,w8,w52,w6,w3],[w19,w8,w52,w6,w3],[w177,w2,w8,w6,w3],[w2,w8,w52,w6,w7],[w31,w2,w8,w52,w6],[w24,w126,w0,w6,w3],[w2,w402,w8,w6,w3],[w403,w2,w8,w6,w3],[w137,w2,w8,w0,w6],[w2,w0,w404,w15,w3],[w98,w5,w0,w6,w65],[w5,w0,w6,w273,w3],[w23,w2,w94,w6,w3],[w23,w2,w51,w8,w7],[w5,w126,w0,w6,w7],[w5,w8,w0,w97,w7],[w19,w79,w5,w8,w6],[w5,w8,w129,w6,w33],[w5,w260,w0,w6,w7],[w77,w79,w5,w8,w6],[w2,w0,w94,w6,w7],[w2,w8,w45,w6,w7],[w5,w0,w12,w81,w7],[w24,w2,w0,w81,w7],[w274,w2,w0,w81,w7],[w5,w0,w81,w7,w33],[w66,w2,w0,w81,w7],[w184,w0,w6,w12,w3],[w184,w2,w0,w6,w7],[w44,w0,w160,w1,w3],[w2,w0,w160,w1,w32],[w275,w0,w1,w4,w3],[w44,w45,w1,w4,w3],[w44,w0,w107,w4,w3],[w2,w0,w107,w4,w32],[w2,w0,w276,w1,w4],[w2,w45,w1,w4,w32],[w39,w2,w35,w0,w7],[w269,w2,w0,w6,w3],[w39,w2,w45,w6,w3],[w39,w2,w51,w0,w7],[w39,w2,w52,w6,w3],[w105,w185,w5,w0,w3],[w2,w26,w52,w15,w3],[w185,w2,w5,w0,w37],[w0,w157,w1,w12,w3],[w2,w0,w157,w1,w7],[w45,w1,w65,w4,w3],[w277,w0,w1,w4,w3],[w278,w2,w0,w1,w4],[w2,w45,w1,w4,w37],[w2,w154,w1,w4,w37],[w0,w279,w15,w65,w3],[w45,w15,w65,w4,w3],[w277,w0,w15,w4,w3],[w278,w2,w0,w15,w4],[w5,w0,w273,w4,w37],[w19,w79,w5,w15,w4],[w5,w49,w15,w4,w186],[w221,w79,w5,w15,w4],[w2,w0,w279,w15,w37],[w2,w45,w15,w4,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_5 : LevelN true s30_T 4 s30_d_4_5 := levelStep_fast (nl := 33) (nx := s30_x_3) (decHints s30_P 20 [17455710216677290575,4594783499775659955,6124420439545463795,269330675921983]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_6 : List (List Nat) := [[w55,w45,w1,w12,w3],[w55,w2,w45,w1,w7],[w2,w0,w405,w6,w3],[w2,w41,w45,w6,w3],[w2,w41,w52,w6,w3],[w19,w5,w56,w6,w27],[w5,w0,w6,w406,w27],[w137,w0,w1,w12,w4],[w23,w171,w1,w12,w3],[w45,w1,w12,w4,w7],[w183,w0,w1,w4,w7],[w10,w51,w0,w12,w7],[w146,w0,w6,w12,w7],[w10,w50,w0,w12,w7],[w280,w0,w1,w4,w7],[w281,w0,w6,w12,w3],[w10,w45,w6,w12,w3],[w10,w183,w0,w6,w3],[w2,w56,w52,w6,w3],[w282,w0,w1,w4,w7],[w283,w0,w1,w4,w7],[w10,w137,w2,w0,w6],[w62,w45,w1,w4,w3],[w146,w0,w62,w6,w3],[w2,w45,w1,w4,w46],[w146,w2,w0,w6,w46],[w23,w2,w171,w1,w7],[w146,w44,w0,w6,w3],[w146,w2,w0,w6,w32],[w10,w5,w0,w97,w7],[w45,w1,w4,w7,w33],[w137,w0,w1,w4,w33],[w209,w0,w1,w4,w7],[w10,w51,w0,w7,w33],[w146,w0,w6,w7,w33],[w284,w0,w1,w4,w7],[w2,w51,w56,w0,w7],[w281,w2,w0,w6,w7],[w10,w2,w45,w6,w7],[w10,w2,w0,w45,w7],[w10,w2,w45,w7],[w10,w137,w2,w0,w7],[w0,w285,w1,w4,w33],[w222,w0,w1,w4,w33],[w10,w50,w0,w7,w33],[w286,w0,w1,w4,w7],[w208,w5,w0,w1,w4],[w10,w2,w0,w154,w7],[w10,w222,w2,w0,w7],[w2,w56,w45,w6,w3],[w137,w0,w6,w1,w12],[w0,w407,w6,w12,w3],[w23,w45,w1,w12,w3],[w0,w147,w6,w12,w7],[w45,w6,w1,w12,w7],[w183,w0,w6,w1,w7],[w280,w0,w6,w1,w7],[w24,w0,w97,w1,w7],[w282,w0,w6,w1,w7],[w283,w0,w6,w1,w7],[w0,w147,w62,w6,w3],[w62,w45,w6,w1,w3],[w2,w0,w147,w6,w46],[w2,w45,w6,w1,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_6 : LevelN true s30_T 4 s30_d_4_6 := levelStep_fast (nl := 33) (nx := s30_x_3) (decHints s30_P 25 [2591769793603501839,17820464407927453263,1117173147577433984,17874642910617502975,2465546066]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_7 : List (List Nat) := [[w23,w2,w45,w1,w7],[w275,w0,w6,w1,w3],[w44,w45,w6,w1,w3],[w44,w0,w287,w6,w3],[w44,w0,w107,w6,w3],[w44,w0,w147,w6,w3],[w148,w0,w107,w6,w3],[w2,w0,w107,w6,w32],[w2,w0,w130,w107,w6],[w2,w0,w276,w6,w1],[w2,w45,w6,w1,w32],[w2,w0,w287,w6,w32],[w2,w0,w147,w6,w32],[w66,w0,w97,w1,w7],[w259,w5,w0,w6,w1],[w0,w147,w6,w7,w33],[w0,w285,w6,w1,w33],[w45,w6,w1,w7,w33],[w137,w0,w6,w1,w33],[w209,w0,w6,w1,w7],[w222,w0,w6,w1,w33],[w286,w0,w6,w1,w7],[w208,w5,w0,w6,w1],[w2,w0,w408,w6,w7],[w284,w0,w6,w1,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_7 : LevelN true s30_T 4 s30_d_4_7 := levelStep_fast (nl := 33) (nx := s30_x_3) (decHints s30_P 9 [17820590843176943375,3569150807908]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4 : List (List Nat) := (((s30_d_4_0 ++ s30_d_4_1) ++ (s30_d_4_2 ++ s30_d_4_3)) ++ ((s30_d_4_4 ++ s30_d_4_5) ++ (s30_d_4_6 ++ s30_d_4_7)))
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := (LevelN_append (LevelN_append (LevelN_append s30_l_4_0 s30_l_4_1) (LevelN_append s30_l_4_2 s30_l_4_3)) (LevelN_append (LevelN_append s30_l_4_4 s30_l_4_5) (LevelN_append s30_l_4_6 s30_l_4_7)))
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_4 : 473 = s30_d_4.length := by decide +kernel
def s30_d_5_0 : List (List Nat) := [[w0,w11,w1,w4,w9,w18],[w8,w0,w11,w6,w3,w9],[w0,w11,w1,w4,w83,w9],[w28,w0,w14,w4,w3,w9],[w0,w17,w1,w42,w3,w9],[w0,w11,w15,w4,w3,w9],[w104,w0,w11,w1,w4,w9],[w0,w11,w1,w4,w70,w9],[w20,w0,w17,w1,w3,w9],[w29,w0,w14,w1,w4,w9],[w29,w0,w17,w1,w4,w9],[w29,w0,w11,w6,w1,w9],[w29,w10,w0,w11,w1,w9],[w0,w25,w1,w4,w3,w9],[w131,w0,w1,w4,w3,w9],[w0,w14,w1,w4,w9,w155],[w0,w14,w6,w4,w3,w9],[w0,w14,w6,w3,w9],[w0,w14,w4,w9,w54],[w48,w0,w1,w4,w3,w9],[w0,w17,w6,w1,w3,w9],[w10,w0,w17,w1,w3,w9],[w0,w17,w1,w4,w9,w54],[w11,w1,w16,w4,w3,w9],[w23,w11,w1,w4,w3,w9],[w0,w11,w1,w4,w9,w7],[w10,w0,w11,w6,w3,w9],[w11,w6,w1,w16,w3,w9],[w23,w11,w6,w1,w3,w9],[w0,w25,w6,w1,w3,w9],[w0,w11,w6,w1,w9,w7],[w0,w11,w6,w1,w3,w33],[w0,w61,w1,w4,w3,w9],[w0,w11,w1,w4,w95,w9],[w10,w0,w61,w1,w3,w9],[w10,w0,w11,w1,w95,w9],[w49,w11,w1,w4,w9],[w0,w223,w1,w4,w9],[w22,w0,w15,w4,w3,w9],[w104,w22,w0,w1,w4,w9],[w22,w0,w1,w4,w70,w9],[w26,w38,w1,w4,w3,w9],[w20,w38,w1,w4,w3,w9],[w29,w0,w38,w1,w4,w9],[w0,w57,w1,w4,w3,w9],[w111,w0,w1,w4,w3,w9],[w288,w0,w38,w1,w4,w9],[w0,w38,w6,w1,w3,w9],[w10,w0,w38,w1,w3,w9],[w0,w38,w1,w4,w9,w54],[w0,w72,w1,w4,w3,w9],[w21,w0,w1,w4,w9,w156],[w29,w21,w0,w1,w4,w9],[w21,w0,w6,w4,w3,w9],[w21,w0,w6,w3,w9],[w21,w0,w4,w9,w54],[w0,w100,w1,w4,w3,w9],[w13,w0,w1,w4,w9,w18],[w13,w8,w0,w6,w3,w9],[w13,w0,w1,w4,w83,w9],[w13,w0,w1,w4,w70,w9],[w29,w161,w0,w1,w4,w9],[w29,w13,w0,w6,w1,w9],[w29,w10,w13,w0,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 118 [1146434536144565248,10517945277785011192,4841163110096409077,17888195457533357834,4557712402161005810,17294033735227834865,3400492868278239042,5738709830499706105,17362203963011625203,4549756297179049810,17361728080684467440,4554251104153055084,1031083453015572492,5112781111097757006,143921008046505807,17606523810332538959,4891120361449487718,31]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w13,w0,w1,w4,w9,w7],[w13,w0,w6,w1,w9,w7],[w13,w0,w6,w1,w3,w33],[w13,w49,w0,w1,w4,w9],[w13,w49,w1,w4,w9],[w0,w59,w1,w4,w9,w18],[w0,w59,w1,w4,w3,w76],[w8,w0,w59,w6,w3,w9],[w5,w0,w1,w4,w9,w46],[w5,w8,w0,w6,w9,w18],[w5,w8,w0,w6,w3,w76],[w24,w8,w0,w6,w3,w9],[w5,w0,w6,w15,w3,w9],[w5,w8,w6,w16,w3,w9],[w23,w5,w8,w6,w3,w9],[w5,w8,w0,w6,w9,w7],[w5,w8,w0,w6,w3,w33],[w87,w0,w1,w4,w83,w9],[w5,w0,w1,w4,w32,w9],[w289,w0,w1,w4,w83,w9],[w5,w0,w1,w4,w290,w9],[w39,w5,w0,w6,w3,w9],[w39,w5,w0,w4,w9,w54],[w112,w5,w0,w1,w3,w9],[w5,w26,w0,w15,w3,w9],[w29,w5,w0,w15,w4,w9],[w104,w5,w0,w6,w1,w9],[w5,w0,w1,w4,w9,w37],[w5,w0,w15,w4,w9,w54],[w96,w0,w15,w4,w3,w9],[w5,w0,w15,w4,w9,w37],[w5,w0,w15,w4,w3,w186],[w263,w5,w0,w15,w4,w3],[w5,w49,w1,w4,w42,w9],[w5,w0,w1,w4,w291,w9],[w5,w0,w1,w4,w9,w292],[w80,w0,w1,w4,w70,w9],[w5,w0,w1,w4,w9,w293],[w5,w41,w0,w6,w3,w9],[w294,w0,w1,w4,w70,w9],[w5,w0,w6,w1,w70,w9],[w10,w5,w0,w1,w70,w9],[w5,w0,w295,w1,w4,w9],[w20,w5,w49,w1,w4,w9],[w29,w224,w0,w1,w4,w9],[w29,w187,w0,w1,w4,w9],[w29,w120,w0,w6,w1,w9],[w29,w10,w120,w0,w1,w9],[w5,w0,w162,w1,w4,w9],[w29,w10,w5,w0,w6,w9],[w5,w0,w6,w162,w1,w9],[w149,w5,w0,w6,w1,w9],[w29,w24,w0,w6,w1,w9],[w29,w5,w0,w6,w1,w33],[w188,w5,w0,w1,w4,w9],[w29,w5,w60,w1,w4,w9],[w10,w188,w5,w0,w1,w9],[w296,w10,w5,w0,w1,w9],[w29,w10,w113,w0,w1,w9],[w29,w10,w5,w60,w1,w9],[w29,w10,w5,w56,w1,w9],[w24,w0,w1,w4,w9,w7],[w24,w0,w1,w4,w3,w33],[w10,w24,w0,w6,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 61 [5711679711140575311,15595717051897673150,10328144896831782919,14205181234574725455,3887555519991406342,401365734788308464,17338613434234588928,9008806212226047745]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_2 : List (List Nat) := [[w189,w5,w0,w1,w4,w9],[w10,w5,w0,w6,w9,w7],[w66,w0,w1,w4,w9,w7],[w10,w5,w0,w6,w3,w33],[w5,w56,w0,w6,w3,w9],[w0,w52,w6,w1,w3,w9],[w24,w0,w6,w1,w9,w7],[w24,w0,w6,w1,w3,w33],[w5,w0,w6,w1,w9,w46],[w189,w5,w0,w6,w1,w9],[w5,w0,w6,w1,w32,w9],[w66,w0,w6,w1,w9,w7],[w5,w129,w0,w6,w1,w9],[w190,w5,w0,w1,w4,w9],[w10,w225,w0,w1,w3,w9],[w190,w10,w5,w0,w1,w9],[w10,w5,w178,w0,w1,w9],[w49,w297,w1,w4,w9],[w5,w49,w1,w4,w298,w9],[w226,w5,w49,w1,w4,w9],[w5,w49,w1,w4,w76],[w132,w0,w11,w1,w4,w3],[w0,w30,w17,w1,w4,w3],[w0,w30,w11,w6,w1,w3],[w10,w0,w30,w11,w1,w3],[w88,w2,w0,w17,w1,w3],[w19,w0,w11,w1,w4,w18],[w0,w11,w1,w4,w18,w76],[w191,w0,w11,w1,w4,w18],[w2,w0,w17,w1,w4,w18],[w2,w0,w11,w6,w1,w18],[w10,w2,w0,w11,w1,w18],[w2,w8,w0,w17,w6,w3],[w8,w0,w11,w6,w12,w3],[w36,w8,w0,w11,w6,w3],[w19,w8,w0,w11,w6,w3],[w2,w0,w11,w6,w15,w3],[w2,w8,w11,w6,w16,w3],[w2,w8,w0,w25,w6,w3],[w2,w8,w0,w11,w6,w7],[w31,w2,w8,w0,w11,w6],[w2,w17,w1,w69,w42,w3],[w55,w2,w11,w1,w58,w3],[w2,w0,w14,w58,w4,w3],[w2,w0,w14,w58,w3],[w409,w2,w0,w1,w4,w3],[w2,w0,w17,w1,w58,w3],[w2,w11,w1,w58,w16,w3],[w2,w0,w157,w1,w58,w3],[w2,w11,w1,w92,w42,w3],[w2,w0,w17,w1,w92,w3],[w2,w0,w410,w1,w92,w3],[w40,w2,w17,w1,w42,w3],[w40,w2,w11,w15,w4,w3],[w40,w2,w0,w17,w6,w3],[w40,w2,w11,w16,w4,w3],[w2,w0,w11,w6,w81,w3],[w40,w0,w11,w6,w12,w3],[w40,w2,w11,w6,w16,w3],[w40,w2,w0,w25,w6,w3],[w40,w2,w0,w11,w6,w7],[w2,w0,w11,w1,w4,w32],[w34,w2,w0,w14,w4,w3],[w34,w2,w0,w17,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_2 : LevelN true s30_T 5 s30_d_5_2 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 106 [6266002387187588884,1215716637930878932,14916041176964449266,170928007211415294,9723640006721697520,270162405599674849,7130522057055341887,8019344158836473600,13182048684894124874,6869664762641641472,17482720857756224261,11458951004543718173,5329551716060896753,17771159000757958047,1864751067787170]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_3 : List (List Nat) := [[w2,w0,w82,w14,w4,w3],[w2,w0,w14,w4,w3,w83],[w114,w2,w0,w14,w4,w3],[w28,w2,w0,w14,w6,w3],[w10,w28,w2,w0,w14,w3],[w19,w28,w0,w14,w4,w3],[w39,w2,w0,w14,w4,w3],[w39,w2,w0,w11,w6,w3],[w19,w0,w11,w1,w4,w89],[w2,w26,w0,w14,w6,w3],[w2,w0,w25,w1,w42,w3],[w266,w2,w0,w1,w4,w3],[w2,w0,w14,w6,w42,w3],[w2,w0,w14,w15,w4,w3],[w19,w0,w17,w1,w42,w3],[w48,w2,w0,w1,w42,w3],[w2,w0,w17,w15,w1,w3],[w2,w0,w17,w15,w3],[w104,w2,w0,w17,w1,w3],[w2,w0,w11,w1,w4,w37],[w0,w11,w15,w65,w4,w3],[w105,w0,w11,w15,w4,w3],[w19,w0,w11,w15,w4,w3],[w2,w11,w15,w16,w4,w3],[w2,w0,w94,w15,w4,w3],[w2,w0,w11,w15,w4,w37],[w98,w2,w0,w11,w15,w4],[w2,w0,w14,w121,w4,w3],[w19,w0,w11,w1,w4,w133],[w55,w2,w0,w14,w6,w3],[w55,w2,w11,w1,w16,w3],[w2,w41,w0,w17,w1,w3],[w2,w41,w0,w11,w6,w3],[w2,w0,w17,w1,w3,w70],[w90,w2,w0,w17,w1,w3],[w20,w2,w0,w25,w1,w3],[w20,w2,w0,w14,w6,w3],[w19,w20,w0,w17,w1,w3],[w48,w20,w2,w0,w1,w3],[w20,w2,w0,w61,w1,w3],[w19,w0,w14,w1,w4,w27],[w2,w0,w14,w6,w3,w27],[w2,w0,w14,w4,w27,w54],[w19,w0,w17,w1,w4,w27],[w19,w0,w11,w6,w1,w27],[w2,w0,w11,w6,w78,w3],[w19,w10,w0,w11,w1,w27],[w2,w0,w223,w1,w4,w27],[w2,w0,w14,w122,w4,w3],[w2,w0,w17,w1,w102,w3],[w29,w2,w0,w14,w6,w3],[w0,w14,w119,w1,w4,w3],[w23,w2,w14,w1,w4,w3],[w2,w0,w14,w1,w4,w109],[w131,w2,w0,w25,w1,w3],[w0,w25,w119,w1,w4,w3],[w143,w0,w25,w1,w4,w3],[w2,w0,w25,w1,w175,w3],[w142,w2,w0,w25,w1,w3],[w19,w0,w25,w1,w4,w3],[w23,w2,w25,w1,w4,w3],[w48,w2,w0,w25,w4,w3],[w2,w0,w25,w1,w4,w109],[w158,w2,w0,w25,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_3 : LevelN true s30_T 5 s30_d_5_3 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 74 [17739405838762902063,9939553204291694822,6916175501446282895,3593840745546474228,17825237395419962879,16071084479870426949,11489806966165730625,17518429987842235896,8502461222538461663,9520029495303029215,450886990086816223,2158887753059221983,3673320873353404324,16112378916280933787,23617]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_4 : List (List Nat) := [[w10,w2,w0,w25,w1,w3],[w2,w0,w25,w1,w3,w74],[w47,w2,w0,w25,w1,w3],[w2,w0,w14,w6,w299,w3],[w179,w2,w0,w14,w6,w3],[w131,w2,w0,w14,w6,w3],[w19,w131,w0,w1,w4,w3],[w131,w2,w0,w6,w1,w3],[w10,w131,w2,w0,w1,w3],[w2,w0,w14,w6,w3,w155],[w93,w2,w0,w14,w4,w155],[w300,w2,w0,w14,w6,w3],[w0,w14,w1,w12,w4,w3],[w2,w14,w1,w16,w4,w3],[w2,w0,w14,w1,w4,w7],[w10,w2,w0,w14,w6,w3],[w0,w14,w6,w1,w12,w3],[w2,w14,w6,w1,w16,w3],[w23,w2,w14,w6,w1,w3],[w2,w0,w14,w6,w1,w7],[w0,w14,w6,w12,w4,w3],[w0,w14,w12,w4,w3],[w36,w0,w14,w6,w4,w3],[w2,w0,w14,w6,w175,w3],[w142,w2,w0,w14,w6,w3],[w19,w0,w14,w6,w4,w3],[w2,w0,w14,w16,w4,w3],[w2,w14,w6,w16,w4,w3],[w23,w2,w14,w6,w4,w3],[w2,w0,w14,w6,w4,w7],[w2,w0,w14,w4,w3,w7],[w2,w0,w14,w4,w7],[w67,w2,w0,w14,w4,w3],[w31,w2,w0,w14,w6,w4],[w2,w0,w14,w6,w3,w74],[w47,w2,w0,w14,w6,w3],[w2,w0,w192,w14,w6,w3],[w227,w2,w0,w14,w6,w3],[w2,w0,w14,w411,w6,w3],[w412,w2,w0,w14,w6,w3],[w2,w0,w14,w6,w12,w3],[w0,w14,w6,w12,w3],[w36,w0,w14,w6,w3],[w228,w2,w0,w14,w6,w3],[w19,w0,w14,w6,w3],[w2,w53,w0,w14,w6,w3],[w2,w0,w14,w6,w16,w3],[w2,w14,w6,w16,w3],[w23,w2,w0,w14,w6,w3],[w23,w2,w14,w6,w3],[w34,w2,w0,w14,w6,w3],[w2,w0,w14,w6,w3,w7],[w2,w0,w14,w6,w7],[w67,w2,w0,w14,w6,w3],[w31,w2,w0,w14,w6],[w2,w0,w134,w14,w4,w3],[w68,w2,w0,w14,w4,w3],[w68,w2,w14,w4,w3],[w2,w0,w14,w4,w54,w74],[w2,w0,w14,w43,w4,w3],[w2,w0,w14,w43,w3],[w2,w0,w413,w1,w4,w3],[w414,w2,w0,w1,w4,w3],[w2,w0,w14,w106,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_4 : LevelN true s30_T 5 s30_d_5_4 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 175 [589738222718785008,7740557440423934388,1727608191005667967,18014011317953719291,5899613191288889243,16101808986505847541,2161339740737964113,11743226050395549541,11487474414896930564,18419559111008197372,16070238879339238685,17297094282286329953,315778725678360093,17617861791344762779,7052455564325919617,18186062236381806666,16090906130292793210,17584056219455000417,4560721875820474516,2128780344785509880,13353055223239145807,17847750975915695615,17620333201089593191,7052425996101869315,17690024963242674162,2157408889209842535,12640271849778962391,3416829655638835699,17960829220824237754,438434]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_5 : List (List Nat) := [[w2,w63,w14,w1,w4,w3],[w2,w84,w14,w1,w4,w3],[w0,w17,w119,w1,w4,w3],[w23,w2,w17,w1,w4,w3],[w2,w0,w17,w1,w4,w109],[w2,w0,w17,w6,w301,w3],[w48,w2,w0,w17,w6,w3],[w48,w2,w0,w1,w175,w3],[w48,w142,w2,w0,w1,w3],[w19,w48,w0,w1,w4,w3],[w48,w2,w0,w6,w1,w3],[w48,w2,w0,w6,w4,w3],[w48,w2,w0,w6,w3],[w75,w48,w2,w0,w4,w3],[w48,w2,w0,w1,w3,w74],[w47,w48,w2,w0,w1,w3],[w47,w2,w0,w17,w1,w302],[w2,w84,w17,w1,w4,w3],[w0,w17,w1,w12,w4,w3],[w2,w17,w1,w16,w4,w3],[w2,w0,w17,w1,w4,w7],[w0,w17,w6,w1,w12,w3],[w0,w17,w1,w12,w3],[w36,w0,w17,w6,w1,w3],[w19,w0,w17,w6,w1,w3],[w2,w0,w17,w1,w16,w3],[w2,w17,w6,w1,w16,w3],[w2,w17,w1,w16,w3],[w23,w2,w17,w6,w1,w3],[w2,w0,w17,w6,w1,w7],[w2,w0,w17,w1,w3,w7],[w2,w0,w17,w1,w7],[w67,w2,w0,w17,w1,w3],[w31,w2,w0,w17,w6,w1],[w2,w0,w60,w17,w1,w3],[w2,w0,w17,w1,w3,w95],[w19,w10,w0,w17,w1,w3],[w2,w49,w17,w1,w4,w3],[w68,w2,w17,w1,w4,w3],[w2,w0,w180,w1,w4,w3],[w415,w2,w0,w1,w4,w3],[w2,w0,w17,w1,w54,w74],[w2,w0,w17,w1,w43,w3],[w103,w2,w0,w17,w1,w3],[w2,w0,w17,w106,w1,w3],[w2,w63,w17,w1,w4,w3],[w47,w2,w63,w17,w1,w3],[w2,w0,w63,w17,w1,w3],[w2,w63,w17,w1,w3],[w47,w2,w84,w17,w1,w3],[w2,w0,w17,w91,w1,w3],[w11,w1,w12,w16,w4,w3],[w23,w11,w1,w12,w4,w3],[w0,w25,w1,w12,w4,w3],[w0,w11,w1,w12,w4,w7],[w31,w0,w11,w1,w12,w4],[w10,w0,w11,w6,w12,w3],[w10,w0,w11,w1,w12,w3],[w73,w0,w11,w1,w4,w3],[w36,w11,w1,w16,w4,w3],[w2,w25,w1,w16,w4,w3],[w2,w11,w1,w16,w4,w7],[w31,w2,w11,w1,w16,w4],[w10,w2,w11,w6,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_5 : LevelN true s30_T 5 s30_d_5_5 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 126 [16109642704112974175,4043654680066846849,12628927342764751743,16111660637225491963,12667213437153114753,6911612966209592829,2157473875747535292,17762723773015068441,18135812209636401146,10511360795560864029,15562067426381004722,17546551893837084991,18425738410759151542,18352072952813447197,16099147239138648058,16082625375722797441,16138644314395245457,17777607212327304849,2159809895405027269,17514335333908631306,18343135953708769035,18275566541128642453,16860738000151177245,6861829952031555247,16092801766538223101,2115035902670512529,18266413866877001204,477908250761591325]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_6 : List (List Nat) := [[w19,w11,w1,w16,w4,w3],[w10,w2,w11,w1,w16,w3],[w36,w23,w11,w1,w4,w3],[w23,w2,w11,w1,w4,w7],[w23,w31,w2,w11,w1,w4],[w10,w23,w2,w11,w6,w3],[w19,w23,w11,w1,w4,w3],[w10,w23,w2,w11,w1,w3],[w36,w0,w25,w1,w4,w3],[w2,w0,w25,w1,w4,w7],[w31,w2,w0,w25,w1,w4],[w10,w2,w0,w25,w6,w3],[w36,w0,w11,w1,w4,w7],[w10,w2,w0,w11,w6,w7],[w19,w0,w11,w1,w4,w7],[w2,w0,w127,w1,w4,w3],[w0,w11,w1,w4,w7,w33],[w77,w0,w11,w1,w4,w7],[w2,w0,w127,w1,w4,w7],[w10,w2,w0,w11,w1,w7],[w2,w0,w11,w1,w43,w7],[w2,w128,w11,w1,w4,w3],[w10,w31,w2,w0,w11,w6],[w2,w0,w61,w6,w1,w3],[w2,w0,w61,w6,w3],[w10,w36,w0,w11,w6,w3],[w19,w10,w0,w11,w6,w3],[w2,w0,w303,w6,w1,w3],[w2,w63,w11,w6,w1,w3],[w2,w84,w11,w6,w1,w3],[w2,w0,w11,w6,w91,w3],[w11,w6,w1,w12,w16,w3],[w23,w11,w6,w1,w12,w3],[w0,w25,w6,w1,w12,w3],[w0,w25,w1,w12,w3],[w0,w416,w6,w1,w12,w3],[w0,w11,w6,w1,w12,w7],[w31,w0,w11,w6,w1,w12],[w73,w0,w11,w6,w1,w3],[w0,w62,w11,w6,w1,w3],[w2,w0,w11,w6,w1,w46],[w23,w2,w11,w1,w16,w3],[w2,w0,w25,w1,w16,w3],[w36,w11,w6,w1,w16,w3],[w19,w11,w6,w1,w16,w3],[w2,w25,w6,w1,w16,w3],[w2,w25,w1,w16,w3],[w2,w11,w6,w1,w16,w7],[w31,w2,w11,w6,w1,w16],[w2,w11,w6,w15,w16,w3],[w23,w2,w268,w6,w1,w3],[w36,w23,w11,w6,w1,w3],[w19,w23,w11,w6,w1,w3],[w23,w2,w25,w6,w1,w3],[w23,w2,w11,w6,w1,w7],[w23,w31,w2,w11,w6,w1],[w44,w0,w11,w6,w1,w3],[w2,w0,w11,w6,w1,w32],[w34,w2,w0,w25,w1,w3],[w0,w25,w119,w6,w1,w3],[w143,w0,w25,w6,w1,w3],[w2,w0,w25,w1,w12,w3],[w36,w0,w25,w6,w1,w3],[w228,w2,w0,w25,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_6 : LevelN true s30_T 5 s30_d_5_6 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 170 [17343090181356985850,17930142631218620701,2157459459913001501,18132019843737706410,16106312604655249949,13339092900885362321,2161305287053320671,9158899419955822538,5340704704332111359,4187769033597690335,16103216350351127231,3170149169987713441,15356704491826422239,18329369428779332271,16120070126491932189,16094725638628703760,17780148644883068337,16103497869635299357,11203824748618184881,4248511993926103519,2161553957743097791,17752991359367765767,6493610442595884898,16090218827408585183,18352695274173758641,17667370778116611979,2105465754267671325,17708680727810523615,5007979824579308573,13969966343357112799,2158552164717764086,18088619083288403899,17762086952339242591,18141026630750035831,16121793750266666887,17995752849767529665,13969915484042947613,14636118915135905279,17497011887009071583,15645]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_7 : List (List Nat) := [[w19,w0,w25,w6,w1,w3],[w48,w2,w0,w25,w6,w3],[w2,w0,w25,w6,w1,w109],[w158,w2,w0,w25,w6,w1],[w2,w0,w25,w6,w1,w7],[w2,w0,w25,w1,w3,w7],[w2,w0,w25,w1,w7],[w67,w2,w0,w25,w1,w3],[w31,w2,w0,w25,w6,w1],[w19,w0,w11,w6,w1,w7],[w2,w0,w127,w6,w1,w3],[w36,w0,w11,w6,w1,w7],[w0,w11,w6,w1,w7,w33],[w77,w0,w11,w6,w1,w7],[w2,w0,w127,w6,w1,w7],[w85,w0,w11,w6,w1,w3],[w2,w128,w11,w6,w1,w3],[w2,w214,w11,w6,w1,w3],[w142,w2,w0,w61,w1,w3],[w19,w0,w61,w1,w4,w3],[w47,w2,w0,w61,w1,w3],[w144,w2,w11,w1,w4,w3],[w10,w2,w63,w11,w1,w3],[w10,w2,w84,w11,w1,w3],[w2,w0,w60,w61,w1,w3],[w2,w254,w0,w61,w1,w3],[w2,w0,w61,w1,w3,w95],[w19,w10,w0,w61,w1,w3],[w10,w2,w178,w11,w1,w3],[w10,w144,w2,w11,w1,w3],[w417,w2,w0,w1,w4,w3],[w0,w11,w1,w43,w99,w3],[w2,w0,w180,w1,w43,w3],[w418,w2,w0,w1,w4,w3],[w2,w11,w1,w215,w4,w3],[w2,w26,w138,w1,w42,w3],[w2,w0,w181,w1,w42,w3],[w2,w0,w138,w15,w4,w3],[w20,w2,w0,w181,w1,w3],[w2,w26,w193,w1,w4,w3],[w20,w2,w193,w1,w4,w3],[w2,w0,w94,w193,w4,w3],[w22,w0,w30,w1,w4,w18],[w22,w8,w0,w30,w6,w3],[w22,w2,w0,w1,w4,w46],[w22,w2,w8,w0,w6,w18],[w22,w0,w1,w4,w18,w76],[w22,w8,w0,w6,w12,w3],[w22,w2,w0,w6,w15,w3],[w22,w2,w8,w6,w16,w3],[w23,w22,w2,w8,w6,w3],[w22,w2,w8,w0,w6,w7],[w22,w2,w0,w1,w4,w32],[w39,w22,w2,w0,w6,w3],[w19,w22,w0,w1,w4,w89],[w112,w22,w2,w0,w1,w3],[w22,w2,w26,w0,w15,w3],[w22,w2,w0,w1,w4,w37],[w22,w0,w15,w65,w4,w3],[w105,w22,w0,w15,w4,w3],[w19,w22,w0,w15,w4,w3],[w22,w2,w0,w15,w4,w37],[w98,w22,w2,w0,w15,w4],[w19,w22,w0,w1,w4,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_7 : LevelN true s30_T 5 s30_d_5_7 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 99 [13815633747305091551,16099242501115485691,9015628943562634961,17920350258189619679,7745379871209008413,2158844761152282475,16941966392602779533,18059961779967883711,2161378037725904675,18289645633792528141,13256857735090827163,16276005883611307917,9358352432329975472,5757322140720176634,18046451081419926516,15122839187799092765,18239005314074515452,2161008599036197503,17339385498236600295,17563842962310250013,17717688334398119875,7934762824302026269,70374130115039]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_8 : List (List Nat) := [[w22,w2,w41,w0,w6,w3],[w22,w0,w1,w12,w4,w7],[w10,w22,w0,w6,w12,w3],[w10,w22,w2,w0,w6,w7],[w22,w0,w1,w4,w7,w33],[w22,w2,w56,w0,w6,w3],[w22,w0,w6,w1,w12,w7],[w22,w0,w62,w6,w1,w3],[w22,w2,w0,w6,w1,w46],[w22,w44,w0,w6,w1,w3],[w22,w2,w0,w6,w1,w32],[w22,w0,w6,w1,w7,w33],[w0,w38,w30,w1,w4,w3],[w2,w0,w38,w1,w4,w18],[w2,w8,w0,w38,w6,w3],[w2,w0,w57,w69,w4,w3],[w2,w0,w38,w1,w58,w3],[w2,w0,w38,w1,w92,w3],[w40,w2,w0,w38,w6,w3],[w28,w2,w0,w57,w4,w3],[w20,w2,w26,w38,w1,w3],[w19,w26,w38,w1,w4,w3],[w19,w20,w38,w1,w4,w3],[w20,w2,w38,w6,w1,w3],[w19,w0,w38,w1,w4,w27],[w0,w38,w216,w1,w4,w3],[w2,w0,w38,w1,w4,w217],[w111,w2,w0,w57,w4,w3],[w2,w0,w57,w38,w6,w3],[w0,w57,w216,w1,w4,w3],[w270,w0,w57,w1,w4,w3],[w19,w0,w57,w1,w4,w3],[w2,w0,w57,w1,w4,w217],[w271,w2,w0,w57,w1,w4],[w2,w0,w57,w6,w1,w3],[w2,w0,w57,w6,w4,w3],[w2,w0,w57,w6,w3],[w10,w2,w0,w57,w1,w3],[w75,w2,w0,w57,w4,w3],[w304,w2,w0,w38,w6,w3],[w111,w2,w72,w1,w4,w3],[w19,w111,w0,w1,w4,w3],[w111,w2,w0,w6,w1,w3],[w0,w38,w1,w12,w4,w3],[w2,w0,w38,w1,w4,w7],[w0,w38,w6,w1,w12,w3],[w36,w0,w38,w6,w1,w3],[w19,w0,w38,w6,w1,w3],[w2,w0,w38,w6,w1,w7],[w31,w2,w0,w38,w6,w1],[w19,w10,w0,w38,w1,w3],[w2,w0,w419,w1,w4,w3],[w2,w49,w38,w1,w4,w3],[w68,w2,w38,w1,w4,w3],[w2,w0,w261,w1,w4,w3],[w305,w2,w0,w1,w4,w3],[w2,w0,w38,w1,w43,w3],[w21,w218,w0,w1,w4,w3],[w2,w21,w0,w1,w4,w219],[w2,w229,w72,w1,w4,w3],[w2,w229,w21,w0,w6,w3],[w2,w21,w0,w72,w6,w3],[w2,w192,w72,w1,w4,w3],[w227,w2,w72,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_8 : LevelN true s30_T 5 s30_d_5_8 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 46 [16275905635826877440,2159724370233007607,18222091574956822430,13825520865147588125,16275936614139516156,17429987127931575804,18438263579124686365,17433961128366378781,16091112927190265629,16069672361550279153,25532777713]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_9 : List (List Nat) := [[w19,w0,w72,w1,w4,w3],[w2,w8,w72,w1,w4,w3],[w28,w2,w72,w1,w4,w3],[w2,w72,w1,w4,w3,w27],[w29,w2,w72,w1,w4,w3],[w2,w0,w157,w72,w1,w3],[w230,w2,w0,w72,w1,w3],[w2,w0,w72,w6,w1,w3],[w111,w2,w21,w0,w6,w3],[w306,w2,w21,w0,w6,w3],[w2,w21,w0,w6,w3,w156],[w93,w2,w21,w0,w4,w156],[w231,w2,w21,w0,w6,w3],[w231,w2,w21,w0,w4,w54],[w21,w0,w30,w1,w4,w3],[w2,w21,w0,w1,w4,w18],[w2,w21,w8,w0,w6,w3],[w28,w2,w21,w0,w6,w3],[w2,w0,w420,w1,w4,w3],[w2,w21,w26,w0,w6,w3],[w20,w2,w21,w0,w6,w3],[w19,w21,w0,w1,w4,w27],[w2,w21,w0,w6,w3,w27],[w2,w21,w0,w4,w27,w54],[w2,w262,w0,w1,w4,w3],[w2,w421,w0,w1,w4,w3],[w29,w2,w21,w0,w6,w3],[w21,w0,w1,w12,w4,w3],[w2,w21,w0,w1,w4,w7],[w21,w0,w6,w1,w12,w3],[w2,w21,w0,w6,w1,w7],[w21,w0,w6,w12,w4,w3],[w36,w21,w0,w6,w4,w3],[w142,w2,w21,w0,w6,w3],[w19,w21,w0,w6,w4,w3],[w2,w21,w0,w6,w4,w7],[w2,w21,w0,w4,w3,w7],[w2,w21,w0,w4,w7],[w67,w2,w21,w0,w4,w3],[w31,w2,w21,w0,w6,w4],[w47,w2,w21,w0,w6,w3],[w2,w21,w422,w0,w6,w3],[w423,w2,w21,w0,w6,w3],[w2,w21,w0,w192,w6,w3],[w227,w2,w21,w0,w6,w3],[w2,w21,w0,w6,w12,w3],[w21,w0,w6,w12,w3],[w36,w21,w0,w6,w3],[w228,w2,w21,w0,w6,w3],[w19,w21,w0,w6,w3],[w2,w21,w53,w0,w6,w3],[w2,w21,w0,w6,w16,w3],[w23,w2,w21,w0,w6,w3],[w34,w2,w21,w0,w6,w3],[w2,w21,w0,w6,w3,w7],[w2,w21,w0,w6,w7],[w67,w2,w21,w0,w6,w3],[w31,w2,w21,w0,w6],[w2,w21,w0,w43,w4,w3],[w2,w21,w0,w43,w3],[w0,w100,w30,w1,w4,w3],[w110,w0,w100,w1,w4,w3],[w2,w0,w100,w1,w4,w18],[w71,w2,w0,w100,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_9 : LevelN true s30_T 5 s30_d_5_9 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 112 [2157663472613519839,9159748057556799343,17487522379622576783,18284574865813865528,17374625638793617252,17622566779017617224,16070232282363846429,5674273795182821361,3310146009633352555,361096553416548144,16112609943889149339,5602266864624289538,18154057400809226975,15000910642036097268,16086971088648492788,3314089534205850370,7710183312187323632,17612308482364978244,5411394556205]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_10 : List (List Nat) := [[w2,w8,w0,w100,w6,w3],[w19,w0,w100,w1,w4,w3],[w2,w0,w100,w6,w1,w3],[w2,w0,w100,w6,w4,w3],[w10,w2,w0,w100,w1,w3],[w75,w2,w0,w100,w4,w3],[w13,w0,w30,w1,w4,w18],[w71,w13,w0,w30,w1,w4],[w13,w8,w0,w30,w6,w3],[w132,w13,w0,w1,w4,w3],[w13,w0,w30,w6,w1,w3],[w10,w13,w0,w30,w1,w3],[w13,w2,w0,w1,w4,w46],[w110,w13,w0,w1,w4,w18],[w13,w2,w8,w0,w6,w18],[w19,w13,w0,w1,w4,w18],[w13,w0,w1,w4,w18,w76],[w191,w13,w0,w1,w4,w18],[w13,w2,w49,w1,w4,w18],[w13,w2,w0,w6,w1,w18],[w10,w13,w2,w0,w1,w18],[w424,w2,w0,w1,w4,w3],[w71,w13,w2,w8,w0,w6],[w163,w13,w2,w0,w4,w3],[w13,w2,w8,w0,w58,w3],[w110,w13,w8,w0,w6,w3],[w13,w8,w0,w6,w12,w3],[w36,w13,w8,w0,w6,w3],[w19,w13,w8,w0,w6,w3],[w13,w2,w8,w6,w16,w3],[w23,w13,w2,w8,w6,w3],[w13,w2,w8,w0,w6,w7],[w31,w13,w2,w8,w0,w6],[w159,w2,w0,w6,w4,w3],[w159,w2,w0,w6,w3],[w13,w2,w0,w6,w81,w3],[w40,w13,w0,w6,w12,w3],[w40,w13,w2,w0,w6,w7],[w13,w2,w0,w1,w4,w32],[w2,w425,w0,w1,w4,w3],[w39,w13,w2,w0,w6,w3],[w19,w13,w0,w1,w4,w89],[w13,w2,w41,w0,w6,w3],[w19,w13,w0,w6,w1,w27],[w13,w2,w0,w6,w78,w3],[w19,w10,w13,w0,w1,w27],[w426,w2,w0,w1,w4,w3],[w161,w2,w0,w6,w1,w3],[w10,w161,w2,w0,w1,w3],[w13,w0,w1,w12,w4,w7],[w31,w13,w0,w1,w12,w4],[w73,w13,w0,w1,w4,w3],[w36,w13,w0,w1,w4,w7],[w19,w13,w0,w1,w4,w7],[w13,w0,w1,w4,w7,w33],[w77,w13,w0,w1,w4,w7],[w13,w2,w0,w1,w43,w7],[w13,w2,w0,w6,w91,w3],[w13,w0,w6,w1,w12,w7],[w31,w13,w0,w6,w1,w12],[w73,w13,w0,w6,w1,w3],[w13,w0,w62,w6,w1,w3],[w13,w2,w0,w6,w1,w46],[w13,w44,w0,w6,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_10 : LevelN true s30_T 5 s30_d_5_10 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 36 [17478225160066752316,3310729426013548422,5849595649786246193,1359877278146944772,2158508296210820597,207164612178730975,17582861293230287856,865500351658151981]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_11 : List (List Nat) := [[w13,w2,w0,w6,w1,w32],[w19,w13,w0,w6,w1,w7],[w36,w13,w0,w6,w1,w7],[w13,w0,w6,w1,w7,w33],[w77,w13,w0,w6,w1,w7],[w13,w85,w0,w6,w1,w3],[w2,w0,w427,w1,w4,w3],[w2,w0,w210,w1,w4,w3],[w2,w49,w210,w1,w4,w3],[w13,w49,w307,w1,w4,w3],[w305,w68,w2,w1,w4,w3],[w13,w0,w1,w43,w99,w3],[w132,w0,w59,w1,w4,w3],[w0,w30,w123,w1,w4,w3],[w0,w30,w59,w6,w1,w3],[w10,w0,w30,w59,w1,w3],[w5,w0,w30,w15,w4,w3],[w132,w5,w0,w1,w4,w18],[w50,w0,w30,w1,w4,w18],[w35,w0,w30,w1,w4,w18],[w5,w0,w30,w6,w1,w18],[w10,w5,w0,w30,w1,w18],[w71,w5,w0,w30,w6,w4],[w71,w5,w0,w30,w6],[w132,w5,w8,w0,w6,w3],[w50,w8,w0,w30,w6,w3],[w35,w8,w0,w30,w6,w3],[w51,w8,w0,w30,w6,w3],[w24,w8,w0,w30,w6,w3],[w5,w0,w30,w6,w15,w3],[w5,w8,w30,w6,w16,w3],[w5,w8,w0,w6,w65,w3],[w220,w5,w8,w0,w6,w3],[w5,w8,w0,w30,w6,w7],[w31,w5,w8,w0,w30,w6],[w132,w5,w0,w1,w4,w27],[w5,w0,w30,w1,w4,w7],[w10,w5,w0,w30,w6,w3],[w24,w0,w30,w6,w1,w3],[w220,w5,w0,w6,w1,w3],[w5,w0,w30,w6,w1,w7],[w5,w60,w30,w1,w4,w3],[w10,w113,w0,w30,w1,w3],[w10,w5,w60,w30,w1,w3],[w10,w5,w56,w30,w1,w3],[w103,w5,w30,w1,w4,w3],[w5,w0,w30,w106,w4,w3],[w2,w0,w123,w1,w139,w3],[w88,w2,w0,w123,w1,w3],[w19,w0,w59,w1,w4,w18],[w0,w59,w1,w4,w18,w76],[w191,w0,w59,w1,w4,w18],[w2,w0,w123,w1,w4,w18],[w2,w0,w59,w6,w1,w18],[w10,w2,w0,w59,w1,w18],[w71,w2,w0,w123,w1,w4],[w110,w0,w123,w1,w4,w3],[w2,w8,w0,w123,w6,w3],[w8,w0,w59,w6,w12,w3],[w36,w8,w0,w59,w6,w3],[w19,w8,w0,w59,w6,w3],[w2,w0,w59,w6,w15,w3],[w2,w8,w59,w6,w16,w3],[w2,w8,w0,w59,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_11 : LevelN true s30_T 5 s30_d_5_11 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 61 [17943149542593331935,8155447033140830253,9727158374163743455,5728910750324429535,5411377176536755697,3310374017284788043,15072968849910337729,3314388600107176671,3310517421077618434,18163825790652829458,13911420413246775853,3615824523158343494,716997588148]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_12 : List (List Nat) := [[w31,w2,w8,w0,w59,w6],[w10,w28,w2,w5,w0,w18],[w19,w5,w0,w1,w4,w46],[w5,w0,w1,w4,w46,w308],[w309,w5,w0,w1,w4,w46],[w2,w50,w0,w1,w4,w46],[w2,w35,w0,w1,w4,w46],[w2,w5,w0,w6,w1,w46],[w10,w2,w5,w0,w1,w46],[w2,w5,w0,w15,w4,w18],[w2,w5,w41,w0,w6,w3],[w19,w5,w8,w0,w6,w18],[w164,w0,w1,w4,w18,w76],[w5,w8,w0,w6,w18,w76],[w2,w50,w8,w0,w6,w18],[w2,w35,w8,w0,w6,w18],[w5,w8,w0,w6,w12,w18],[w36,w5,w8,w0,w6,w18],[w191,w5,w8,w0,w6,w18],[w2,w51,w8,w0,w6,w18],[w24,w2,w8,w0,w6,w18],[w2,w5,w0,w6,w15,w18],[w2,w5,w8,w6,w16,w18],[w2,w5,w8,w0,w6,w37],[w310,w2,w5,w8,w0,w6],[w2,w5,w0,w311,w4,w18],[w103,w2,w5,w1,w4,w18],[w2,w5,w63,w1,w4,w18],[w64,w0,w1,w4,w18,w76],[w50,w0,w1,w4,w18,w76],[w35,w0,w1,w4,w18,w76],[w5,w49,w1,w4,w18,w76],[w5,w428,w1,w4,w18,w76],[w5,w0,w6,w1,w18,w76],[w10,w5,w0,w1,w18,w76],[w5,w0,w1,w12,w4,w18],[w10,w2,w5,w0,w6,w18],[w5,w0,w6,w1,w12,w18],[w24,w2,w0,w6,w1,w18],[w2,w5,w0,w6,w1,w37],[w310,w2,w5,w0,w6,w1],[w2,w5,w0,w6,w78,w18],[w2,w5,w60,w1,w4,w18],[w10,w2,w113,w0,w1,w18],[w10,w2,w5,w60,w1,w18],[w10,w2,w5,w56,w1,w18],[w5,w0,w1,w194,w4,w18],[w5,w0,w1,w4,w429,w18],[w2,w5,w0,w165,w4,w18],[w430,w5,w0,w1,w4,w18],[w2,w5,w8,w0,w6,w272],[w71,w5,w8,w0,w6,w12],[w71,w24,w2,w8,w0,w6],[w71,w2,w5,w0,w6,w15],[w71,w2,w5,w8,w6,w16],[w431,w163,w2,w0,w4,w3],[w232,w2,w8,w0,w58,w3],[w312,w2,w5,w0,w6,w3],[w2,w5,w0,w6,w313,w3],[w19,w5,w8,w0,w6,w27],[w50,w8,w0,w12,w4,w3],[w2,w5,w8,w6,w16,w3],[w2,w50,w8,w0,w4,w7],[w182,w2,w5,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_12 : LevelN true s30_T 5 s30_d_5_12 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 39 [17442686622726628063,3311591442511749116,17446806615387987810,17411529647209812525,1359888320484794644,2512923027479444297,15145025896913645052,112865041]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_13 : List (List Nat) := [[w2,w5,w8,w0,w6,w7],[w50,w8,w0,w6,w12,w3],[w2,w8,w52,w6,w1,w3],[w2,w50,w0,w6,w15,w3],[w2,w50,w8,w6,w16,w3],[w23,w2,w50,w8,w6,w3],[w2,w50,w8,w0,w6,w7],[w182,w2,w5,w0,w6,w1],[w51,w8,w0,w12,w4,w3],[w35,w8,w0,w6,w12,w3],[w2,w8,w52,w6,w4,w3],[w145,w2,w5,w0,w4,w3],[w2,w35,w8,w6,w16,w3],[w23,w2,w35,w8,w6,w3],[w2,w51,w8,w0,w4,w7],[w2,w35,w8,w0,w6,w7],[w103,w2,w5,w8,w6,w3],[w2,w5,w8,w63,w6,w3],[w164,w8,w0,w6,w12,w3],[w64,w8,w0,w6,w12,w3],[w51,w8,w0,w6,w12,w3],[w24,w8,w0,w6,w12,w3],[w195,w8,w0,w6,w12,w3],[w115,w8,w0,w6,w12,w3],[w5,w0,w6,w15,w12,w3],[w432,w5,w8,w0,w6,w3],[w5,w8,w6,w12,w16,w3],[w23,w5,w8,w6,w12,w3],[w5,w8,w0,w6,w12,w7],[w31,w5,w8,w0,w6,w12],[w73,w5,w8,w0,w6,w3],[w2,w8,w0,w57,w6,w3],[w2,w8,w0,w52,w6,w3],[w2,w8,w52,w6,w3],[w110,w24,w8,w0,w6,w3],[w36,w24,w8,w0,w6,w3],[w19,w24,w8,w0,w6,w3],[w24,w2,w0,w6,w15,w3],[w24,w2,w8,w6,w16,w3],[w23,w24,w2,w8,w6,w3],[w24,w2,w8,w0,w6,w7],[w31,w24,w2,w8,w0,w6],[w110,w5,w0,w6,w15,w3],[w164,w2,w0,w6,w15,w3],[w36,w5,w0,w6,w15,w3],[w5,w0,w6,w15,w65,w3],[w105,w5,w0,w6,w15,w3],[w19,w5,w0,w6,w15,w3],[w64,w2,w0,w6,w15,w3],[w2,w51,w0,w6,w15,w3],[w2,w150,w0,w6,w15,w3],[w96,w2,w0,w6,w15,w3],[w2,w5,w0,w6,w15,w7],[w31,w2,w5,w0,w6,w15],[w2,w5,w0,w6,w15,w37],[w98,w2,w5,w0,w6,w15],[w44,w5,w8,w0,w6,w3],[w2,w5,w8,w0,w6,w32],[w64,w2,w8,w6,w16,w3],[w145,w2,w5,w0,w6,w3],[w110,w5,w8,w6,w16,w3],[w36,w5,w8,w6,w16,w3],[w19,w5,w8,w6,w16,w3],[w164,w2,w8,w6,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_13 : LevelN true s30_T 5 s30_d_5_13 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 74 [3312030143603538843,17374626975442984946,16083249212528988957,3314053250104030258,16075373329676890211,3312154394328170258,3665651018196008114,16138924361085300217,9380428613208111922,18316948732571820767,13781909833007465261,16071375864237075964,4818574721724402482,4818655007211396593,3310952986142776818,3261782560964820020,13969950763933582047,3313437799157201079,331587396]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_14 : List (List Nat) := [[w2,w51,w8,w6,w16,w3],[w2,w314,w8,w6,w16,w3],[w196,w2,w8,w6,w16,w3],[w145,w2,w5,w8,w6,w3],[w145,w2,w5,w6,w16,w3],[w2,w5,w8,w6,w16,w7],[w31,w2,w5,w8,w6,w16],[w36,w23,w5,w8,w6,w3],[w19,w23,w5,w8,w6,w3],[w23,w2,w51,w8,w6,w3],[w23,w2,w5,w8,w6,w7],[w23,w31,w2,w5,w8,w6],[w19,w5,w8,w0,w6,w7],[w79,w2,w5,w8,w6,w3],[w110,w5,w8,w0,w6,w7],[w36,w5,w8,w0,w6,w7],[w5,w8,w0,w6,w7,w33],[w77,w5,w8,w0,w6,w7],[w164,w2,w8,w0,w6,w7],[w64,w2,w8,w0,w6,w7],[w2,w51,w8,w0,w6,w7],[w2,w151,w8,w0,w6,w7],[w66,w2,w8,w0,w6,w7],[w182,w2,w5,w8,w0,w6],[w2,w5,w8,w129,w6,w7],[w79,w2,w5,w8,w6,w7],[w85,w5,w8,w0,w6,w3],[w2,w5,w315,w0,w6,w3],[w2,w5,w8,w128,w6,w3],[w2,w5,w8,w0,w433,w6],[w2,w5,w0,w15,w58,w3],[w2,w5,w41,w0,w58,w3],[w2,w0,w52,w1,w58,w3],[w44,w5,w0,w1,w58,w3],[w2,w5,w0,w1,w58,w32],[w2,w5,w0,w15,w92,w3],[w87,w163,w2,w0,w4,w3],[w434,w28,w2,w0,w4,w3],[w2,w5,w0,w81,w4,w7],[w184,w2,w0,w6,w4,w3],[w5,w0,w6,w12,w81,w3],[w24,w2,w0,w6,w81,w3],[w274,w2,w0,w6,w81,w3],[w2,w5,w0,w6,w81,w7],[w2,w5,w0,w81,w7],[w40,w24,w0,w6,w12,w3],[w40,w115,w0,w6,w12,w3],[w40,w5,w0,w6,w12,w7],[w184,w2,w0,w6,w3],[w40,w2,w0,w52,w6,w3],[w40,w24,w2,w0,w6,w7],[w40,w44,w5,w0,w6,w3],[w40,w2,w5,w0,w6,w32],[w40,w5,w0,w6,w7,w33],[w40,w66,w2,w0,w6,w7],[w34,w2,w0,w160,w1,w3],[w197,w2,w0,w160,w1,w3],[w87,w44,w0,w1,w4,w3],[w87,w2,w0,w1,w4,w32],[w316,w44,w0,w1,w4,w3],[w316,w2,w0,w1,w4,w32],[w2,w5,w0,w435,w1,w3],[w166,w44,w0,w1,w4,w3],[w108,w44,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_14 : LevelN true s30_T 5 s30_d_5_14 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 81 [17375695590111998431,17668429497171546669,16101545107758474285,3313034003915601986,3313596951840350116,18321451811690700692,4818589858511451181,15289152574622674423,3310252576120643057,17461263902047141893,3831984196197352749,5971564554617104881,5971497325780348404,16085798241796293637,17380848863256901202,9596607543830857005,16129351050785386767,16116785336732743762,1965947730]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_15 : List (List Nat) := [[w44,w5,w0,w1,w4,w32],[w44,w5,w0,w130,w1,w4],[w34,w2,w52,w1,w4,w3],[w34,w2,w0,w107,w4,w3],[w108,w148,w0,w1,w4,w3],[w108,w2,w0,w1,w4,w32],[w108,w2,w0,w130,w1,w4],[w148,w5,w0,w1,w4,w32],[w166,w2,w0,w1,w4,w32],[w19,w5,w0,w1,w4,w32],[w5,w0,w1,w4,w32,w317],[w318,w5,w0,w1,w4,w32],[w64,w2,w0,w1,w4,w32],[w2,w50,w0,w1,w4,w32],[w2,w35,w0,w1,w4,w32],[w2,w319,w0,w1,w4,w32],[w320,w2,w0,w1,w4,w32],[w2,w5,w0,w6,w1,w32],[w10,w2,w5,w0,w1,w32],[w2,w5,w0,w1,w4,w32],[w436,w2,w5,w0,w1,w3],[w2,w5,w0,w82,w15,w3],[w39,w2,w5,w0,w6,w3],[w10,w28,w2,w5,w0,w7],[w28,w2,w52,w6,w1,w3],[w2,w0,w233,w198,w4,w3],[w39,w2,w0,w233,w4,w3],[w39,w2,w0,w124,w6,w3],[w19,w0,w124,w1,w4,w89],[w39,w2,w5,w41,w0,w3],[w437,w39,w2,w0,w6,w3],[w321,w39,w2,w0,w6,w3],[w185,w2,w5,w0,w1,w3],[w39,w2,w5,w0,w15,w3],[w39,w2,w50,w0,w6,w3],[w39,w2,w35,w0,w6,w3],[w39,w2,w5,w0,w4,w7],[w438,w39,w2,w0,w6,w3],[w39,w5,w0,w6,w12,w3],[w36,w39,w5,w0,w6,w3],[w19,w39,w5,w0,w6,w3],[w64,w39,w2,w0,w6,w3],[w39,w2,w51,w0,w6,w3],[w39,w24,w2,w0,w6,w3],[w39,w2,w5,w6,w16,w3],[w23,w39,w2,w5,w6,w3],[w39,w2,w5,w0,w6,w7],[w31,w39,w2,w5,w0,w6],[w39,w2,w5,w0,w43,w3],[w19,w5,w0,w6,w1,w89],[w19,w10,w5,w0,w1,w89],[w2,w5,w0,w6,w322,w3],[w439,w112,w2,w0,w1,w3],[w440,w112,w2,w0,w1,w3],[w2,w5,w441,w0,w1,w3],[w19,w112,w5,w0,w1,w3],[w112,w2,w50,w0,w1,w3],[w2,w50,w26,w0,w15,w3],[w5,w26,w0,w15,w65,w3],[w105,w5,w26,w0,w15,w3],[w19,w5,w26,w0,w15,w3],[w2,w150,w26,w0,w15,w3],[w96,w2,w26,w0,w15,w3],[w185,w2,w5,w0,w15,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_15 : LevelN true s30_T 5 s30_d_5_15 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 25 [17965667901507326687,18253897810126554413,17946629342895269165,1082603335059502381,7124415759196237305,6209888166701575667,438857655007]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_16 : List (List Nat) := [[w2,w5,w26,w0,w15,w37],[w98,w2,w5,w26,w0,w15],[w35,w26,w0,w1,w12,w3],[w2,w35,w26,w1,w16,w3],[w2,w35,w26,w0,w1,w7],[w51,w26,w0,w1,w12,w3],[w2,w26,w52,w6,w1,w3],[w64,w2,w26,w1,w16,w3],[w2,w51,w26,w1,w16,w3],[w2,w51,w26,w0,w1,w7],[w19,w5,w0,w15,w4,w27],[w2,w5,w0,w15,w101,w3],[w2,w442,w0,w6,w1,w3],[w150,w0,w1,w65,w4,w3],[w96,w0,w1,w65,w4,w3],[w50,w0,w15,w65,w4,w3],[w5,w0,w1,w65,w4,w37],[w98,w5,w0,w1,w65,w4],[w105,w96,w0,w1,w4,w3],[w96,w2,w0,w1,w4,w37],[w98,w96,w2,w0,w1,w4],[w105,w5,w0,w1,w4,w37],[w2,w150,w0,w1,w4,w37],[w2,w50,w0,w15,w4,w37],[w19,w5,w0,w1,w4,w37],[w5,w0,w1,w4,w37,w186],[w221,w5,w0,w1,w4,w37],[w64,w2,w0,w1,w4,w37],[w2,w50,w0,w1,w4,w37],[w2,w323,w0,w1,w4,w37],[w324,w2,w0,w1,w4,w37],[w2,w5,w49,w1,w4,w37],[w79,w2,w5,w1,w4,w37],[w2,w5,w0,w1,w43,w37],[w2,w5,w49,w15,w4,w3],[w68,w2,w5,w15,w4,w3],[w2,w5,w0,w15,w43,w3],[w64,w0,w15,w65,w4,w3],[w150,w0,w15,w65,w4,w3],[w96,w0,w15,w65,w4,w3],[w443,w0,w15,w65,w4,w3],[w444,w0,w15,w65,w4,w3],[w5,w0,w15,w65,w4,w37],[w98,w5,w0,w15,w65,w4],[w5,w0,w15,w253,w65,w3],[w445,w5,w0,w15,w4,w3],[w2,w0,w52,w15,w4,w3],[w105,w96,w0,w15,w4,w3],[w19,w96,w0,w15,w4,w3],[w96,w2,w0,w15,w4,w37],[w98,w96,w2,w0,w15,w4],[w44,w5,w0,w15,w4,w3],[w2,w5,w0,w15,w4,w32],[w19,w5,w0,w15,w4,w37],[w79,w2,w5,w15,w4,w3],[w105,w5,w0,w15,w4,w37],[w5,w0,w15,w4,w37,w186],[w221,w5,w0,w15,w4,w37],[w64,w2,w0,w15,w4,w37],[w2,w150,w0,w15,w4,w37],[w2,w323,w0,w15,w4,w37],[w324,w2,w0,w15,w4,w37],[w2,w5,w49,w15,w4,w37],[w79,w2,w5,w15,w4,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_16 : LevelN true s30_T 5 s30_d_5_16 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 50 [5971610357518983903,10672954297919352319,4679911674959756143,4912858360173912799,14280346395534320351,3313278093312615135,3310813894413459414,2368619823159762918,7934767923498069500,3310553503565378271,8277395310627708711,16093382312764323316,1292940872134817394,374433149663]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_17 : List (List Nat) := [[w2,w5,w0,w15,w43,w37],[w446,w5,w0,w15,w4,w3],[w105,w98,w5,w0,w15,w4],[w2,w5,w41,w0,w121,w3],[w19,w5,w0,w6,w1,w133],[w2,w5,w0,w6,w325,w3],[w125,w112,w2,w0,w1,w3],[w80,w112,w2,w0,w1,w3],[w447,w20,w2,w0,w1,w3],[w55,w51,w0,w1,w12,w3],[w448,w2,w0,w6,w1,w3],[w55,w2,w51,w0,w1,w7],[w199,w2,w0,w107,w4,w3],[w20,w2,w0,w107,w6,w3],[w80,w44,w0,w1,w4,w3],[w80,w2,w0,w1,w4,w32],[w80,w2,w0,w6,w136,w3],[w80,w2,w41,w0,w6,w3],[w449,w20,w2,w0,w1,w3],[w125,w44,w0,w1,w4,w3],[w125,w2,w0,w1,w4,w32],[w2,w5,w450,w0,w4,w3],[w125,w2,w41,w0,w6,w3],[w2,w41,w0,w123,w1,w3],[w2,w41,w0,w326,w6,w3],[w2,w50,w41,w0,w6,w3],[w2,w35,w41,w0,w6,w3],[w5,w41,w0,w6,w12,w3],[w36,w5,w41,w0,w6,w3],[w19,w5,w41,w0,w6,w3],[w451,w2,w41,w0,w6,w3],[w64,w2,w41,w0,w6,w3],[w2,w51,w41,w0,w6,w3],[w24,w2,w41,w0,w6,w3],[w2,w5,w41,w6,w16,w3],[w23,w2,w5,w41,w6,w3],[w2,w5,w41,w0,w6,w7],[w31,w2,w5,w41,w0,w6],[w2,w5,w0,w6,w327,w3],[w20,w2,w52,w6,w1,w3],[w73,w5,w0,w1,w4,w27],[w19,w5,w0,w1,w4,w135],[w19,w167,w5,w0,w1,w4],[w2,w5,w56,w6,w3,w27],[w2,w5,w0,w6,w234,w3],[w19,w10,w5,w0,w6,w27],[w328,w2,w5,w0,w6,w3],[w5,w0,w6,w78,w12,w3],[w73,w5,w0,w6,w1,w27],[w19,w24,w0,w6,w1,w27],[w24,w2,w0,w6,w78,w3],[w167,w2,w5,w0,w1,w7],[w2,w5,w0,w6,w78,w7],[w19,w5,w0,w6,w1,w135],[w19,w167,w5,w0,w6,w1],[w19,w5,w0,w6,w78,w27],[w5,w0,w6,w78,w194,w3],[w19,w5,w60,w1,w4,w27],[w19,w5,w56,w1,w4,w27],[w19,w10,w113,w0,w1,w27],[w19,w10,w5,w60,w1,w27],[w19,w10,w5,w56,w1,w27],[w2,w5,w0,w165,w101,w3],[w452,w2,w5,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_17 : LevelN true s30_T 5 s30_d_5_17 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 27 [17974674331069346527,18181840047116050354,17490418405125316457,2085675750528068513,1290050386135482207,16121695]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_18 : List (List Nat) := [[w19,w5,w0,w165,w4,w27],[w2,w224,w0,w122,w4,w3],[w2,w187,w0,w1,w200,w3],[w2,w187,w0,w1,w102,w3],[w329,w2,w5,w0,w6,w3],[w2,w5,w0,w162,w1,w7],[w264,w2,w0,w6,w1,w3],[w10,w2,w453,w0,w1,w3],[w24,w0,w1,w12,w4,w7],[w31,w24,w0,w1,w12,w4],[w10,w24,w0,w6,w12,w3],[w0,w52,w1,w12,w4,w3],[w10,w24,w0,w1,w12,w3],[w73,w24,w0,w1,w4,w3],[w115,w0,w1,w12,w4,w7],[w31,w115,w0,w1,w12,w4],[w10,w115,w0,w6,w12,w3],[w35,w53,w0,w1,w12,w3],[w5,w0,w1,w12,w4,w46],[w23,w35,w0,w1,w12,w3],[w5,w0,w1,w12,w4,w32],[w51,w0,w1,w12,w4,w7],[w35,w0,w6,w1,w12,w7],[w10,w5,w0,w6,w12,w7],[w73,w5,w0,w1,w4,w7],[w64,w0,w1,w12,w4,w7],[w50,w0,w1,w12,w4,w7],[w195,w0,w1,w12,w4,w7],[w35,w0,w1,w12,w4,w7],[w151,w0,w1,w12,w4,w7],[w66,w0,w1,w12,w4,w7],[w10,w5,w0,w1,w12,w7],[w5,w0,w1,w12,w43,w7],[w10,w31,w5,w0,w6,w12],[w10,w50,w0,w6,w12,w3],[w5,w56,w0,w6,w12,w3],[w10,w64,w0,w6,w12,w3],[w10,w51,w0,w6,w12,w3],[w10,w195,w0,w6,w12,w3],[w73,w10,w5,w0,w6,w3],[w5,w0,w6,w91,w12,w3],[w36,w0,w52,w1,w4,w3],[w2,w53,w52,w1,w4,w3],[w2,w0,w52,w1,w4,w7],[w31,w2,w0,w52,w1,w4],[w10,w2,w0,w52,w6,w3],[w24,w0,w62,w1,w4,w3],[w24,w2,w0,w1,w4,w46],[w24,w44,w0,w1,w4,w3],[w24,w2,w0,w1,w4,w32],[w36,w24,w0,w1,w4,w7],[w10,w24,w2,w0,w6,w7],[w19,w24,w0,w1,w4,w7],[w24,w0,w1,w4,w7,w33],[w77,w24,w0,w1,w4,w7],[w10,w24,w2,w0,w1,w7],[w24,w2,w0,w1,w43,w7],[w24,w85,w0,w1,w4,w3],[w10,w31,w24,w2,w0,w6],[w24,w2,w56,w0,w6,w3],[w10,w36,w24,w0,w6,w3],[w19,w10,w24,w0,w6,w3],[w24,w2,w0,w6,w91,w3],[w51,w0,w62,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_18 : LevelN true s30_T 5 s30_d_5_18 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 61 [17811160177597542559,9430265138292719707,16081509238268505585,6874795368168354946,11202754610078640368,17425218160763110111,17428693260806694957,17428753475873031613,3313667323217179615,3311358209362451200,10965685272832933336,3895324797]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_19 : List (List Nat) := [[w35,w0,w62,w6,w1,w3],[w5,w0,w62,w1,w4,w7],[w31,w5,w0,w62,w1,w4],[w10,w5,w0,w62,w6,w3],[w36,w5,w0,w1,w4,w46],[w2,w51,w0,w1,w4,w46],[w2,w35,w0,w6,w1,w46],[w10,w2,w5,w0,w6,w46],[w2,w35,w53,w1,w16,w3],[w235,w2,w5,w1,w4,w3],[w2,w35,w53,w0,w1,w7],[w330,w2,w5,w0,w1,w4],[w2,w5,w0,w331,w1,w4],[w10,w2,w5,w0,w16,w7],[w2,w5,w56,w6,w16,w3],[w10,w36,w5,w0,w16,w3],[w23,w2,w35,w0,w1,w7],[w19,w5,w0,w1,w4,w201],[w44,w51,w0,w1,w4,w3],[w44,w35,w0,w6,w1,w3],[w44,w5,w0,w1,w4,w7],[w31,w44,w5,w0,w1,w4],[w10,w44,w5,w0,w6,w3],[w36,w5,w0,w1,w4,w32],[w2,w51,w0,w1,w4,w32],[w2,w35,w0,w6,w1,w32],[w10,w2,w5,w0,w6,w32],[w10,w34,w2,w5,w0,w7],[w10,w36,w34,w5,w0,w3],[w85,w5,w0,w1,w4,w7],[w19,w10,w5,w0,w6,w7],[w2,w5,w0,w6,w91,w7],[w51,w0,w1,w4,w7,w33],[w35,w0,w6,w1,w7,w33],[w10,w5,w0,w6,w7,w33],[w36,w66,w0,w1,w4,w7],[w10,w66,w2,w0,w6,w7],[w10,w2,w50,w0,w6,w7],[w2,w5,w56,w0,w6,w7],[w10,w36,w5,w0,w6,w7],[w77,w10,w5,w0,w6,w7],[w10,w64,w2,w0,w6,w7],[w10,w2,w51,w0,w6,w7],[w10,w2,w51,w0,w7],[w10,w2,w151,w0,w6,w7],[w5,w0,w6,w1,w99,w7],[w66,w0,w1,w4,w3,w33],[w19,w66,w0,w1,w4,w7],[w19,w79,w5,w0,w1,w4],[w64,w0,w1,w4,w7,w33],[w50,w0,w1,w4,w7,w33],[w35,w0,w1,w4,w7,w33],[w151,w0,w1,w4,w7,w33],[w66,w0,w1,w4,w7,w33],[w332,w0,w1,w4,w7,w33],[w333,w0,w1,w4,w7,w33],[w5,w129,w0,w1,w4,w33],[w149,w5,w0,w1,w4,w33],[w10,w5,w0,w1,w7,w33],[w5,w0,w1,w43,w7,w33],[w5,w0,w1,w454,w7,w33],[w2,w0,w334,w1,w4,w7],[w2,w335,w0,w1,w4,w7],[w77,w66,w0,w1,w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_19 : LevelN true s30_T 5 s30_d_5_19 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 76 [12795534721832420063,318099648720795327,18307377853218791903,10224629053179012397,10583254146457309919,11037751571453128182,16076041833313637087,14496511153308126098,10583184201633170929,18343969448874961741,14496507892114380845,17955275595895201604,18032873462774670047,16085219539245064717,7651035634297861282,406132184572374513]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_20 : List (List Nat) := [[w10,w66,w2,w0,w1,w7],[w66,w2,w0,w1,w43,w7],[w5,w0,w336,w1,w4,w7],[w77,w5,w0,w1,w4,w135],[w337,w5,w0,w1,w4,w7],[w77,w79,w5,w0,w1,w4],[w10,w2,w50,w0,w7],[w5,w0,w1,w202,w4,w7],[w5,w0,w1,w4,w99,w7],[w5,w0,w1,w43,w99,w7],[w168,w2,w0,w1,w43,w7],[w10,w85,w5,w0,w6,w3],[w31,w2,w5,w56,w0,w6],[w2,w50,w56,w0,w6,w3],[w2,w5,w56,w192,w6,w3],[w36,w5,w56,w0,w6,w3],[w19,w5,w56,w0,w6,w3],[w2,w51,w56,w0,w6,w3],[w2,w5,w236,w0,w6,w3],[w0,w52,w6,w1,w12,w3],[w24,w0,w6,w1,w12,w7],[w31,w24,w0,w6,w1,w12],[w73,w24,w0,w6,w1,w3],[w0,w455,w6,w1,w12,w3],[w456,w0,w6,w1,w12,w3],[w115,w0,w6,w1,w12,w7],[w31,w115,w0,w6,w1,w12],[w73,w115,w0,w6,w1,w3],[w51,w53,w0,w1,w12,w3],[w5,w0,w6,w1,w12,w46],[w23,w51,w0,w1,w12,w3],[w5,w0,w6,w1,w12,w32],[w5,w457,w0,w6,w12,w3],[w5,w0,w6,w1,w12,w458],[w73,w5,w0,w6,w1,w7],[w64,w0,w6,w1,w12,w7],[w51,w0,w6,w1,w12,w7],[w50,w0,w6,w1,w12,w7],[w195,w0,w6,w1,w12,w7],[w151,w0,w6,w1,w12,w7],[w66,w0,w6,w1,w12,w7],[w5,w0,w6,w338,w12,w3],[w73,w5,w0,w6,w338,w3],[w36,w0,w52,w6,w1,w3],[w19,w0,w52,w6,w1,w3],[w2,w53,w52,w6,w1,w3],[w34,w2,w52,w6,w1,w3],[w2,w0,w57,w52,w6,w3],[w2,w0,w52,w6,w1,w7],[w31,w2,w0,w52,w6,w1],[w24,w0,w62,w6,w1,w3],[w24,w2,w0,w6,w1,w46],[w24,w44,w0,w6,w1,w3],[w24,w2,w0,w6,w1,w32],[w19,w24,w0,w6,w1,w7],[w36,w24,w0,w6,w1,w7],[w24,w0,w6,w1,w7,w33],[w77,w24,w0,w6,w1,w7],[w24,w85,w0,w6,w1,w3],[w0,w62,w152,w6,w1,w3],[w237,w0,w62,w6,w1,w3],[w39,w5,w0,w62,w6,w3],[w5,w0,w62,w6,w1,w46],[w203,w5,w0,w62,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_20 : LevelN true s30_T 5 s30_d_5_20 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 73 [11736170757131989279,13801894535227432724,16112241132665434190,3314053250372467858,207071222223101744,11221331951885448436,15721487213776380639,18420530927001051871,17344170756800490029,18100775919524437765,16085763800721988872,2161220808806890802,16122937179028950799,17622635858012097794,207012707841341997,17560343625759323102,1359934251102837549,0]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_21 : List (List Nat) := [[w64,w0,w62,w6,w1,w3],[w51,w0,w62,w6,w1,w3],[w50,w0,w62,w6,w1,w3],[w459,w5,w0,w6,w1,w3],[w5,w0,w62,w6,w1,w7],[w31,w5,w0,w62,w6,w1],[w238,w0,w152,w6,w1,w3],[w39,w2,w0,w152,w6,w3],[w2,w0,w152,w6,w1,w46],[w203,w2,w0,w152,w6,w1],[w238,w39,w5,w0,w6,w3],[w237,w39,w2,w0,w6,w3],[w39,w2,w5,w0,w6,w46],[w39,w203,w2,w5,w0,w6],[w238,w5,w0,w6,w1,w46],[w237,w2,w0,w6,w1,w46],[w19,w5,w0,w6,w1,w46],[w36,w5,w0,w6,w1,w46],[w5,w0,w6,w1,w46,w308],[w309,w5,w0,w6,w1,w46],[w64,w2,w0,w6,w1,w46],[w2,w51,w0,w6,w1,w46],[w2,w50,w0,w6,w1,w46],[w64,w2,w53,w1,w16,w3],[w235,w2,w5,w0,w1,w3],[w2,w51,w53,w1,w16,w3],[w235,w2,w5,w6,w1,w3],[w2,w51,w53,w0,w1,w7],[w330,w2,w5,w0,w6,w1],[w2,w5,w0,w331,w6,w1],[w196,w2,w0,w6,w15,w3],[w2,w314,w0,w6,w15,w3],[w23,w2,w460,w0,w6,w3],[w19,w5,w0,w6,w1,w201],[w23,w2,w51,w0,w1,w7],[w166,w44,w0,w6,w1,w3],[w108,w44,w0,w6,w1,w3],[w44,w5,w41,w0,w6,w3],[w44,w5,w0,w6,w1,w32],[w44,w5,w0,w130,w6,w1],[w461,w5,w0,w6,w1,w3],[w64,w44,w0,w6,w1,w3],[w44,w51,w0,w6,w1,w3],[w44,w50,w0,w6,w1,w3],[w44,w5,w0,w6,w1,w7],[w31,w44,w5,w0,w6,w1],[w34,w2,w0,w107,w6,w3],[w108,w148,w0,w6,w1,w3],[w108,w2,w41,w0,w6,w3],[w108,w2,w0,w6,w1,w32],[w108,w2,w0,w130,w6,w1],[w148,w5,w41,w0,w6,w3],[w166,w2,w41,w0,w6,w3],[w2,w5,w41,w0,w6,w32],[w2,w5,w41,w0,w130,w6],[w148,w5,w0,w6,w1,w32],[w166,w2,w0,w6,w1,w32],[w19,w5,w0,w6,w1,w32],[w36,w5,w0,w6,w1,w32],[w5,w0,w6,w1,w32,w317],[w318,w5,w0,w6,w1,w32],[w64,w2,w0,w6,w1,w32],[w2,w51,w0,w6,w1,w32],[w2,w50,w0,w6,w1,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_21 : LevelN true s30_T 5 s30_d_5_21 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 47 [18411523809350038239,16075930886756854573,13969926547981712305,16101545113932468727,16072136368921115058,1008158565857098433,12889083528199987169,3314564525841919484,2085425210167844620,2030548366659404255,14042143571137577695,5489309340105715186,155345443013343]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_22 : List (List Nat) := [[w2,w319,w0,w6,w1,w32],[w320,w2,w0,w6,w1,w32],[w66,w0,w6,w1,w3,w33],[w19,w66,w0,w6,w1,w7],[w19,w79,w5,w0,w6,w1],[w85,w5,w0,w6,w1,w7],[w64,w0,w6,w1,w7,w33],[w51,w0,w6,w1,w7,w33],[w50,w0,w6,w1,w7,w33],[w151,w0,w6,w1,w7,w33],[w66,w0,w6,w1,w7,w33],[w332,w0,w6,w1,w7,w33],[w333,w0,w6,w1,w7,w33],[w5,w129,w0,w6,w1,w33],[w149,w5,w0,w6,w1,w33],[w2,w0,w334,w6,w1,w7],[w2,w335,w0,w6,w1,w7],[w36,w66,w0,w6,w1,w7],[w77,w66,w0,w6,w1,w7],[w5,w0,w336,w6,w1,w7],[w77,w5,w0,w6,w1,w135],[w2,w5,w0,w6,w165,w7],[w337,w5,w0,w6,w1,w7],[w2,w5,w236,w0,w6,w7],[w77,w79,w5,w0,w6,w1],[w5,w0,w6,w1,w202,w7],[w85,w5,w0,w6,w91,w3],[w19,w5,w0,w1,w4,w204],[w10,w339,w2,w5,w0,w3],[w19,w10,w225,w0,w1,w3],[w19,w10,w5,w0,w1,w204],[w2,w49,w265,w1,w4,w3],[w68,w2,w462,w1,w4,w3],[w68,w340,w5,w1,w4,w3],[w68,w2,w5,w1,w4,w32],[w168,w0,w1,w4,w99,w3],[w168,w0,w1,w43,w99,w3],[w463,w0,w1,w43,w99,w3],[w2,w0,w464,w1,w43,w3],[w5,w0,w465,w1,w43,w3],[w2,w5,w0,w1,w43,w46],[w340,w5,w0,w1,w43,w3],[w2,w5,w0,w1,w43,w32],[w341,w0,w1,w202,w4,w3],[w2,w5,w466,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_22 : LevelN true s30_T 5 s30_d_5_22 := levelStep_fast (nl := 473) (nx := s30_x_4) (decHints s30_P 37 [11830383113003609584,3312203514439516895,14042131476641931164,16126314905922514427,15014848315921470626,12983313413705659639,3310377581638828767,4818829808450592732,2815930340921117]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := ((((s30_d_5_0 ++ s30_d_5_1) ++ (s30_d_5_2 ++ (s30_d_5_3 ++ s30_d_5_4))) ++ ((s30_d_5_5 ++ (s30_d_5_6 ++ s30_d_5_7)) ++ (s30_d_5_8 ++ (s30_d_5_9 ++ s30_d_5_10)))) ++ (((s30_d_5_11 ++ (s30_d_5_12 ++ s30_d_5_13)) ++ (s30_d_5_14 ++ (s30_d_5_15 ++ s30_d_5_16))) ++ ((s30_d_5_17 ++ (s30_d_5_18 ++ s30_d_5_19)) ++ (s30_d_5_20 ++ (s30_d_5_21 ++ s30_d_5_22)))))
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s30_l_5_0 s30_l_5_1) (LevelN_append s30_l_5_2 (LevelN_append s30_l_5_3 s30_l_5_4))) (LevelN_append (LevelN_append s30_l_5_5 (LevelN_append s30_l_5_6 s30_l_5_7)) (LevelN_append s30_l_5_8 (LevelN_append s30_l_5_9 s30_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s30_l_5_11 (LevelN_append s30_l_5_12 s30_l_5_13)) (LevelN_append s30_l_5_14 (LevelN_append s30_l_5_15 s30_l_5_16))) (LevelN_append (LevelN_append s30_l_5_17 (LevelN_append s30_l_5_18 s30_l_5_19)) (LevelN_append s30_l_5_20 (LevelN_append s30_l_5_21 s30_l_5_22)))))
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 1453 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := [[w8,w0,w11,w1,w4,w3,w9],[w28,w0,w11,w1,w4,w3,w9],[w26,w0,w11,w1,w4,w3,w9],[w0,w11,w1,w4,w42,w3,w9],[w55,w0,w11,w1,w4,w3,w9],[w20,w0,w11,w1,w4,w3,w9],[w29,w0,w11,w1,w4,w9],[w0,w14,w1,w4,w3,w9],[w0,w17,w1,w4,w3,w9],[w0,w11,w6,w1,w4,w3,w9],[w0,w11,w6,w1,w3,w9],[w10,w0,w11,w1,w4,w3,w9],[w10,w0,w11,w1,w3,w9],[w0,w11,w1,w4,w9,w54],[w22,w26,w0,w1,w4,w3,w9],[w22,w0,w1,w4,w42,w3,w9],[w55,w22,w0,w1,w4,w3,w9],[w20,w22,w0,w1,w4,w3,w9],[w29,w22,w0,w1,w4,w9],[w0,w38,w1,w4,w3,w9],[w21,w0,w1,w4,w3,w9],[w13,w8,w0,w1,w4,w3,w9],[w28,w13,w0,w1,w4,w3,w9],[w13,w26,w0,w1,w4,w3,w9],[w20,w13,w0,w1,w4,w3,w9],[w29,w13,w0,w1,w4,w9],[w13,w0,w6,w1,w4,w3,w9],[w13,w0,w6,w1,w3,w9],[w10,w13,w0,w1,w3,w9],[w13,w0,w1,w4,w9,w54],[w8,w0,w59,w1,w4,w3,w9],[w28,w5,w8,w0,w4,w3,w9],[w5,w53,w0,w1,w4,w3,w9],[w88,w5,w0,w1,w4,w3,w9],[w5,w8,w0,w1,w4,w9,w18],[w5,w0,w1,w4,w9,w18],[w5,w8,w0,w1,w4,w3,w76],[w5,w8,w0,w6,w4,w3,w9],[w5,w8,w0,w6,w3,w9],[w87,w28,w0,w1,w4,w3,w9],[w34,w5,w0,w1,w4,w3,w9],[w5,w0,w82,w1,w4,w3,w9],[w28,w5,w0,w1,w4,w83,w9],[w5,w0,w1,w4,w83,w9],[w29,w28,w5,w0,w1,w4,w9],[w26,w0,w124,w1,w4,w3,w9],[w39,w5,w0,w1,w4,w3,w9],[w20,w5,w26,w0,w1,w3,w9],[w5,w26,w0,w1,w42,w3,w9],[w5,w26,w0,w6,w1,w3,w9],[w10,w5,w26,w0,w1,w3,w9],[w5,w26,w0,w1,w4,w9,w54],[w29,w5,w0,w1,w4,w42,w9],[w5,w0,w6,w1,w42,w3,w9],[w5,w0,w15,w1,w4,w3,w9],[w5,w0,w15,w4,w3,w9],[w5,w0,w1,w4,w42,w9,w54],[w104,w5,w0,w1,w4,w9],[w5,w0,w121,w1,w4,w3,w9],[w55,w20,w5,w0,w1,w3,w9],[w55,w5,w0,w6,w1,w3,w9],[w55,w5,w0,w1,w4,w9,w54],[w80,w20,w0,w1,w4,w3,w9],[w5,w41,w0,w1,w4,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 597 [17629357533452116720,11758806787663283571,13433213918386859979,6530222646334161916,1439778607742694469,5269012179818052383,4778199333164855359,311579623585428724,6697682981894521332,12969448500678095167,3527179487512097871,14673851629447106396,13242083682538484559,5192638226052957173,1099757033436955380,17610469015604380751,6266846615286849281,3521608162582938869,17582138497852991223,14218392283345339539,5976420801405480710,590217305153289984,765617779337201775,14628359341031345099,6174980448053489867,6578386133623024128,716391060809126235,14603325596487307180,14280776008729623802,345535798785145546,17680925838045280842,17293894721336566301,17607891817236253481,18210944158526327750,11459960545169052189,12825917117854757364,17698965508420139807,6614757193690358998,2252937413921685419,13087254663619796803,12339308680972836682,4932301376272157364,590217167243368180,11457251021928205808,11530710773228597000,17618642707403087786,8088992338531840797,8187813064766806811,1377525416007267824,11596970736723431441,12799495466402050315,16076367138336038677,9151501309462925105,6061266231094540976,1230064198475989471,720602611574063583,2160806724936530207,10672955714557818788,2158413841841995543,1228087929890871220,17853427742849806837,3598798082549718933,9443468370612150016,2880930818426642181,14676561651871981313,17704133825568239967,17392764304228330247,12328598184762924821,15443370522895876029,6112748440401550843,5899451212636893407,14613669565339563786,14675750829217752570,225120585052921328,3389515537816018859,9030243965303855871,687]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w20,w5,w0,w1,w4,w70,w9],[w5,w0,w1,w4,w70,w9],[w29,w20,w5,w0,w1,w4,w9],[w20,w5,w0,w6,w1,w3,w9],[w10,w20,w5,w0,w1,w3,w9],[w20,w5,w0,w1,w4,w9,w54],[w29,w120,w0,w1,w4,w9],[w29,w5,w0,w122,w1,w4,w9],[w29,w5,w0,w1,w4,w200,w9],[w29,w5,w0,w1,w102,w4,w9],[w29,w5,w0,w6,w1,w4,w9],[w29,w5,w0,w6,w1,w9],[w29,w10,w5,w0,w1,w4,w9],[w29,w10,w5,w0,w1,w9],[w24,w0,w6,w1,w4,w3,w9],[w5,w0,w1,w16,w4,w3,w9],[w23,w5,w0,w1,w4,w3,w9],[w5,w0,w6,w1,w4,w9,w7],[w5,w0,w1,w4,w9,w7],[w5,w0,w6,w1,w4,w3,w33],[w10,w5,w0,w6,w3,w9],[w24,w0,w6,w1,w3,w9],[w5,w53,w0,w6,w1,w3,w9],[w5,w0,w6,w1,w16,w3,w9],[w23,w5,w0,w6,w1,w3,w9],[w34,w5,w0,w6,w1,w3,w9],[w5,w0,w6,w1,w9,w7],[w5,w0,w6,w1,w3,w33],[w5,w0,w60,w1,w4,w3,w9],[w5,w56,w0,w1,w4,w3,w9],[w5,w0,w1,w4,w95,w9],[w10,w113,w0,w1,w3,w9],[w10,w5,w0,w60,w1,w3,w9],[w10,w5,w56,w0,w1,w3,w9],[w10,w5,w0,w1,w95,w9],[w5,w49,w0,w1,w4,w9],[w5,w49,w1,w4,w9],[w0,w30,w11,w1,w4,w3],[w88,w2,w0,w11,w1,w4,w3],[w2,w0,w11,w1,w4,w3,w18],[w2,w0,w11,w1,w4,w18],[w2,w8,w0,w17,w1,w4,w3],[w2,w8,w0,w11,w6,w1,w3],[w2,w8,w0,w11,w6,w4,w3],[w2,w8,w0,w11,w6,w3],[w10,w2,w8,w0,w11,w1,w3],[w75,w2,w8,w0,w11,w4,w3],[w2,w11,w1,w69,w4,w42,w3],[w55,w2,w11,w1,w69,w4,w3],[w2,w0,w14,w69,w4,w3],[w2,w0,w17,w1,w69,w4,w3],[w2,w0,w11,w1,w58,w4,w3],[w2,w0,w11,w1,w58,w3],[w230,w2,w0,w11,w1,w3],[w2,w0,w11,w1,w342,w3],[w2,w0,w11,w1,w92,w4,w3],[w2,w0,w11,w1,w92,w3],[w40,w2,w11,w1,w4,w42,w3],[w40,w2,w0,w17,w1,w4,w3],[w40,w2,w0,w11,w6,w4,w3],[w40,w2,w0,w11,w6,w3],[w34,w2,w0,w11,w1,w4,w3],[w2,w0,w82,w11,w1,w4,w3],[w2,w0,w11,w1,w4,w3,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 635 [3886836105616666381,16102608501629935373,1083972230311702625,16080929315676168021,1252527856633778273,6030080336103411189,17609601575693272094,17545843122644496305,12823351182818083143,17698947658561380831,17371571191023354893,17601245049678439965,12614883894912730653,12823663908734086933,17703605005505142261,2162031595472488221,1562564321324724703,5359007989890107711,12379177389353588351,5642848089308508016,5730820706587855455,7829259412793725253,1202954445709054316,17703963388429107005,17414013105623837591,17404149417358869571,17294702002813534615,17518794879711179825,5152054330690019121,2242238300302504415,8007330903094812419,17366020162397085444,17651488275648683962,9358245774385103327,2193779978350492690,13254502850316328769,810460622878383,1273097935740932124,9185919476462255356,7052545481110527001,17782119027900282639,1641221988955811751,13018499195275712369,17601307721581256522,10011628475374380829,1185306496460135921,14928899178050877775,486917165228691789,8072877489542622208,17780739486810293687,2157752116271082506,2159130641377779864,1282102144385641640,8971724740463001089,2299120578475654575,3393776736807152380,18423949318553148914,18234865934653475101,10511235632826636573,2158262209072340471,1058301888036986649,12947915088440401392,17983400301544921075,17501191690328713501,4953817754370784231,2161606734146772468,14157379820452785162,963732717831162882,2157225668361568320,13888824173958127418,18218105723997003252,17771731228452577237,6879844298649502898,11664041878242767613,3315775480044499704,16104876322919755268,16116727159788009889,17296243822287668304,11105296157492886045,3822979603447456223,2160779900559155003,16869908827749428458,269937538136541727,4921279836791524336,15743535086738584031,12817081766059570844,2157351733483789671,26011]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w114,w2,w0,w11,w1,w4,w3],[w28,w2,w0,w14,w1,w4,w3],[w28,w2,w0,w14,w4,w3],[w28,w2,w0,w17,w1,w4,w3],[w28,w2,w0,w11,w6,w1,w3],[w10,w28,w2,w0,w11,w1,w3],[w39,w2,w0,w11,w1,w4,w3],[w2,w0,w11,w1,w4,w3,w89],[w2,w26,w0,w14,w1,w4,w3],[w2,w26,w0,w11,w6,w1,w3],[w10,w2,w26,w0,w11,w1,w3],[w2,w0,w14,w1,w4,w42,w3],[w2,w0,w17,w1,w42,w3],[w2,w0,w11,w6,w1,w42,w3],[w2,w0,w11,w15,w1,w4,w3],[w2,w0,w11,w15,w4,w3],[w343,w2,w0,w11,w4,w3],[w104,w2,w0,w11,w1,w4,w3],[w2,w0,w11,w121,w1,w4,w3],[w2,w0,w11,w1,w4,w3,w133],[w55,w2,w0,w14,w1,w4,w3],[w55,w2,w0,w11,w6,w1,w3],[w2,w41,w0,w11,w1,w4,w3],[w2,w0,w11,w1,w4,w3,w70],[w90,w2,w0,w11,w1,w4,w3],[w20,w2,w0,w14,w1,w4,w3],[w20,w2,w0,w17,w1,w4,w3],[w20,w2,w0,w17,w1,w3],[w20,w2,w0,w11,w6,w1,w3],[w10,w20,w2,w0,w11,w1,w3],[w2,w0,w14,w1,w4,w3,w27],[w2,w0,w17,w1,w4,w3,w27],[w2,w0,w11,w6,w1,w3,w27],[w10,w2,w0,w11,w1,w3,w27],[w2,w0,w11,w1,w4,w27,w54],[w2,w0,w11,w78,w1,w4,w3],[w2,w0,w11,w1,w101,w4,w3],[w2,w0,w11,w122,w1,w4,w3],[w2,w0,w11,w1,w102,w4,w3],[w29,w2,w0,w14,w1,w4,w3],[w29,w2,w0,w17,w1,w4,w3],[w29,w2,w0,w11,w6,w1,w3],[w29,w10,w2,w0,w11,w1,w3],[w2,w0,w25,w14,w1,w4,w3],[w2,w0,w25,w1,w4,w3],[w2,w0,w14,w1,w4,w299,w3],[w179,w2,w0,w14,w1,w4,w3],[w131,w2,w0,w14,w1,w4,w3],[w131,w2,w0,w1,w4,w3],[w2,w0,w14,w1,w4,w3,w155],[w300,w2,w0,w14,w1,w4,w3],[w2,w0,w14,w6,w1,w4,w3],[w2,w0,w14,w6,w1,w3],[w2,w0,w14,w6,w4,w3],[w2,w0,w14,w6,w3],[w10,w2,w0,w14,w1,w4,w3],[w10,w2,w0,w14,w1,w3],[w75,w2,w0,w14,w4,w3],[w2,w0,w14,w4,w3,w54],[w93,w2,w0,w14,w4,w3],[w2,w0,w14,w1,w4,w3,w74],[w47,w2,w0,w14,w1,w4,w3],[w2,w0,w25,w17,w1,w4,w3],[w2,w0,w17,w1,w301,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 528 [2160516017590540223,17780042006802345931,17951202952083376925,16071451534870698781,52668749085652913,12816970095615848927,455108756710067198,527166468257657311,13970039175536048319,13969968260653899522,17780738213754649349,10369806125911629579,4268558958885346814,16072849661126820319,12703561577377270465,17726660498310621170,2157378281736723485,2160815085757920700,16135445202402291676,1581149652451590081,11237520173486363103,15122995137094826811,3435185740366224898,2158971405493607934,5827385570148724797,13028838945861000963,16068961939806297587,11321477990113474513,486348742771846245,4268246319323019855,12817075469101888271,12474401222679141879,17563283044232462127,15122806258665643940,12753382691473171704,16275760692354489843,15122871211710201602,16275760692341906938,16275778284571188997,17750196989164420231,16070349671991971357,16085543991042636001,17584573313468070369,8921100828696240019,18311058552435630559,17506018551305138655,16110309213224427427,17428830445488805105,16100120146274416565,10320265242532296689,17322127482342005752,14697055074466783179,18442768167151939371,207143541125611565,3310993307949987330,7114809860577685568,16070075121048608555,1176511849629442,12816963254990996191,5746319358460748475,207095411585778692,1081672095368228349,3310447950969180895,17780001519489441569,15123012733632453661,16077275143490156140,1359912462502256384,1359885957897203191,1359818887679708410,16073086344331714317,16078464128786493474,4768732498200822562,2512817474349744836,10533347932150836726,12972884679056827103,207143541813080754,3313561770000249923,1797695699822703826,17406266806547514079,2157752262014824493,68167453246520267,4612816501785845983,16068917008336291119,17304533947809464370,4840789277098124077,16097690208164905984,10322816453828429842,11614209712413945330,9452475570403291871,14931949002159633119,12911244860792712688,13110505579756779663,4083761936306]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := [[w467,w2,w0,w17,w1,w4,w3],[w48,w2,w0,w17,w1,w4,w3],[w48,w2,w0,w1,w4,w3],[w2,w0,w17,w1,w4,w3,w302],[w468,w2,w0,w17,w1,w4,w3],[w2,w0,w17,w6,w1,w4,w3],[w2,w0,w17,w6,w1,w3],[w10,w2,w0,w17,w1,w3],[w75,w2,w0,w17,w1,w4,w3],[w2,w0,w17,w1,w4,w3,w54],[w93,w2,w0,w17,w1,w4,w3],[w2,w0,w17,w1,w3,w74],[w47,w2,w0,w17,w1,w4,w3],[w47,w2,w0,w17,w1,w3],[w0,w11,w6,w1,w12,w4,w3],[w0,w11,w1,w12,w4,w3],[w2,w0,w11,w1,w16,w4,w3],[w2,w11,w6,w1,w16,w4,w3],[w2,w11,w1,w16,w4,w3],[w23,w2,w11,w6,w1,w4,w3],[w23,w2,w11,w1,w4,w3],[w2,w0,w25,w6,w1,w4,w3],[w2,w0,w11,w6,w1,w4,w7],[w2,w0,w11,w1,w4,w3,w7],[w2,w0,w11,w1,w4,w7],[w67,w2,w0,w11,w1,w4,w3],[w31,w2,w0,w11,w6,w1,w4],[w10,w2,w0,w11,w6,w1,w3],[w10,w2,w0,w11,w6,w3],[w2,w0,w11,w6,w1,w3,w74],[w47,w2,w0,w11,w6,w1,w3],[w0,w11,w6,w1,w12,w3],[w2,w53,w0,w11,w6,w1,w3],[w2,w0,w11,w6,w1,w16,w3],[w2,w11,w6,w1,w16,w3],[w23,w2,w0,w11,w6,w1,w3],[w23,w2,w11,w6,w1,w3],[w34,w2,w0,w11,w6,w1,w3],[w2,w0,w25,w6,w1,w3],[w2,w0,w11,w6,w1,w3,w7],[w2,w0,w11,w6,w1,w7],[w67,w2,w0,w11,w6,w1,w3],[w31,w2,w0,w11,w6,w1],[w239,w2,w0,w11,w1,w4,w3],[w2,w0,w469,w1,w4,w3],[w2,w0,w60,w11,w1,w4,w3],[w2,w0,w61,w1,w4,w3],[w2,w0,w11,w1,w4,w3,w95],[w47,w10,w2,w0,w11,w1,w3],[w10,w2,w0,w60,w11,w1,w3],[w10,w2,w56,w0,w11,w1,w3],[w10,w2,w0,w61,w1,w3],[w10,w2,w0,w11,w1,w3,w95],[w2,w0,w134,w11,w1,w4,w3],[w2,w0,w470,w1,w4,w3],[w2,w49,w11,w1,w4,w3],[w68,w2,w0,w11,w1,w4,w3],[w68,w2,w11,w1,w4,w3],[w2,w0,w223,w1,w4,w3],[w2,w0,w11,w1,w4,w54,w74],[w2,w0,w11,w1,w43,w4,w3],[w2,w0,w11,w1,w43,w3],[w344,w2,w0,w11,w1,w3],[w103,w2,w0,w11,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 730 [16103569474840832811,13149151224562454066,17455675276312895335,16135585989885105197,17848964749596684866,16101545103463502893,1006909518520895554,18105279420368609078,16081004266464719661,4818623949559942210,4553419885960769021,3310518318825549307,12817039128177860389,12877588755411621879,2607019253774364146,16092819368193573599,3312488645628130898,4268186688644386709,4302395539442458847,7471910490255258703,5971548759398492971,445292669588286973,5971556666082157279,16085504317368681400,5047961524424471394,4271151830142213901,4293106876739959644,8515733374939230991,7593877856325231327,16556281588963683830,6666503888417274096,13646715863153992415,16116620836441435641,12682262856908799586,14535857092348095993,13709766111908181959,8937324684666730937,3312065332422800095,7124417195657881889,3314566256232181243,6281950812795957297,3313593206942626527,14816772083230440327,3831995122606406553,16126594218152950779,18218980100330617202,2111939711766349357,8277366823091180255,17907245464468528379,16077232873000853476,3314494156393536306,2158476423529160662,3314633791723402831,18330458817491558168,16120403923413452845,13065751008711717250,12089494145437437782,7458769558534755039,7729470183684890372,16072902253978452703,9430374254008728642,5513214875993552570,9308376074699012732,16094728370746053343,3312628985461798514,3163829285048999825,10893627056025731807,17799034397114987231,1025496058198941584,17326155907694721295,16068888747805972781,17766578427545384818,10583354868059072557,17679212340678972083,10583177704969824557,11190312104048012791,16072955271054987999,10583348739671193602,17294230346303142331,10583179837946448173,10087253726931267070,1886433349061354207,7074577371023933311,11736232392173023920,6498130988657231603,16109426379941389023,16139494570344822562,1886442131060291442,17988185646240867039,12800038298011623397,1007296547516183732,3311470349088120710,18204358887071735689,10533345098507082285,11736370930880814365,12739839689162894846,12889092895068200434,5417253876378250738,18055739705075806943,12889112981880662829,16072681723957141256,3312013656151945890,12817219379354853338,17456760963225268915,14968608341262025773,16130537053713537266,7273527665450942130,16130536999205585631,14496511241837476642,5026825652380353247,17950783665256148468,13741291476803302847,17777603437064351974,4951758327285247021,11253924559717909215,2513003292061504223,4936505473838558797,4657249755283890911,5630307988134740703,2191441326512811508,17562440814773142448,4294670625299999789,17760854872032268767,17357911533672986669,3314019166086745133,3314582117763903669,16113117521025097676,8879756018082623954,15194873760936288059,1796940455546909618,17641408830423359355,11026204066833653037,8571476540692310886,6980532340724629984,5262737858049249289,5971491713291711472,11024821161711170558,16137855376023231984,12782024034618443474,17795180025178204110,563758432664888877,17295004402605555716,13026712431221509421,3904047562688037811]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_4 : List (List Nat) := [[w2,w0,w303,w1,w4,w3],[w2,w0,w11,w106,w1,w4,w3],[w47,w2,w63,w11,w1,w4,w3],[w2,w0,w63,w11,w1,w4,w3],[w2,w63,w11,w1,w4,w3],[w47,w2,w84,w11,w1,w4,w3],[w2,w84,w11,w1,w4,w3],[w2,w0,w11,w91,w1,w4,w3],[w2,w26,w0,w138,w1,w4,w3],[w2,w0,w138,w1,w4,w42,w3],[w55,w2,w0,w138,w1,w4,w3],[w20,w2,w0,w138,w1,w4,w3],[w2,w0,w181,w1,w4,w3],[w2,w0,w193,w1,w4,w3],[w2,w240,w26,w0,w1,w4,w3],[w20,w2,w240,w0,w1,w4,w3],[w22,w8,w0,w30,w1,w4,w3],[w22,w0,w30,w1,w4,w3],[w28,w22,w2,w8,w0,w4,w3],[w22,w2,w53,w0,w1,w4,w3],[w88,w22,w2,w0,w1,w4,w3],[w22,w2,w8,w0,w1,w4,w18],[w22,w2,w0,w1,w4,w18],[w22,w2,w8,w0,w6,w4,w3],[w22,w2,w8,w0,w6,w3],[w34,w22,w2,w0,w1,w4,w3],[w22,w2,w0,w82,w1,w4,w3],[w2,w26,w0,w471,w1,w4,w3],[w39,w22,w2,w0,w1,w4,w3],[w20,w22,w2,w26,w0,w1,w3],[w22,w2,w0,w1,w4,w3,w89],[w140,w22,w2,w0,w1,w4,w3],[w22,w2,w26,w0,w1,w42,w3],[w22,w2,w26,w0,w6,w1,w3],[w10,w22,w2,w26,w0,w1,w3],[w22,w2,w0,w6,w1,w42,w3],[w22,w2,w0,w15,w1,w4,w3],[w22,w2,w0,w15,w4,w3],[w104,w22,w2,w0,w1,w4,w3],[w22,w2,w0,w121,w1,w4,w3],[w22,w2,w0,w1,w4,w3,w133],[w55,w20,w22,w2,w0,w1,w3],[w55,w22,w2,w0,w6,w1,w3],[w472,w20,w2,w0,w1,w4,w3],[w22,w2,w41,w0,w1,w4,w3],[w22,w2,w0,w1,w4,w3,w70],[w90,w22,w2,w0,w1,w4,w3],[w20,w22,w2,w0,w6,w1,w3],[w10,w20,w22,w2,w0,w1,w3],[w29,w22,w2,w0,w1,w4,w27],[w22,w2,w0,w1,w101,w4,w3],[w22,w2,w0,w1,w102,w4,w3],[w22,w0,w6,w1,w12,w4,w3],[w22,w0,w1,w12,w4,w3],[w22,w2,w0,w1,w16,w4,w3],[w23,w22,w2,w0,w1,w4,w3],[w22,w2,w0,w6,w1,w4,w7],[w22,w2,w0,w1,w4,w7],[w10,w22,w2,w0,w6,w3],[w22,w0,w6,w1,w12,w3],[w22,w2,w53,w0,w6,w1,w3],[w22,w2,w0,w6,w1,w16,w3],[w23,w22,w2,w0,w6,w1,w3],[w34,w22,w2,w0,w6,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_4 : LevelN true s30_T 6 s30_d_6_4 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 371 [11325978236755205212,15195048126744551270,3312171986011217802,3311943288105119814,502207294389136502,502260069814890607,18072596618945622127,3311773522875881005,6980460872692981651,11974508196683918845,16122092766236323312,996103687907441618,16097559334806906639,17501062785292696786,2174662754611232045,10087269250806210560,3312973803182808928,2233998652755276078,18040565305826087180,16347869900278418989,1086723158073799954,10016779825410400077,198224354364883083,2450248343251837663,11398031618745088399,6699493041219756767,3310874040998964730,18145811456034994654,16009718516885413756,17586440175142221744,17922513774227434076,10034294403982417197,18415006867923328907,10059063206604656429,2982050834389791455,7544286376581324683,3310825143469662943,17500744071979665039,18017143560630175672,17296550110329675565,10017970472337653852,17500793215930672642,5670391147951682841,10024452989440095339,628550125030137739,2013917178959683328,16347790803080956336,2230089956778499847,16009717229150187537,11398030303630984159,16347817233011976591,17938645461223015098,73789]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_5 : List (List Nat) := [[w22,w2,w0,w6,w1,w7],[w22,w2,w0,w60,w1,w4,w3],[w22,w2,w56,w0,w1,w4,w3],[w10,w22,w2,w0,w60,w1,w3],[w10,w22,w2,w56,w0,w1,w3],[w22,w2,w205,w0,w1,w4,w3],[w103,w22,w2,w0,w1,w4,w3],[w22,w2,w0,w63,w1,w4,w3],[w22,w2,w84,w0,w1,w4,w3],[w2,w8,w0,w38,w1,w4,w3],[w2,w0,w38,w1,w69,w4,w3],[w40,w2,w0,w38,w1,w4,w3],[w28,w2,w0,w38,w1,w4,w3],[w2,w26,w0,w38,w1,w4,w3],[w2,w26,w38,w1,w4,w3],[w20,w2,w0,w38,w1,w4,w3],[w20,w2,w38,w1,w4,w3],[w2,w0,w38,w1,w4,w3,w27],[w29,w2,w0,w38,w1,w4,w3],[w2,w0,w57,w38,w1,w4,w3],[w2,w0,w57,w1,w4,w3],[w2,w0,w38,w1,w473,w4,w3],[w304,w2,w0,w38,w1,w4,w3],[w111,w2,w0,w38,w1,w4,w3],[w111,w2,w0,w1,w4,w3],[w2,w0,w38,w1,w4,w3,w474],[w288,w2,w0,w38,w1,w4,w3],[w2,w0,w38,w6,w1,w4,w3],[w2,w0,w38,w6,w1,w3],[w10,w2,w0,w38,w1,w3],[w75,w2,w0,w38,w1,w4,w3],[w2,w0,w38,w1,w4,w3,w54],[w93,w2,w0,w38,w1,w4,w3],[w47,w2,w0,w38,w1,w4,w3],[w2,w229,w21,w0,w1,w4,w3],[w2,w21,w0,w72,w1,w4,w3],[w2,w0,w72,w1,w4,w3],[w111,w2,w21,w0,w1,w4,w3],[w306,w2,w21,w0,w1,w4,w3],[w2,w21,w0,w1,w4,w3,w156],[w231,w2,w21,w0,w1,w4,w3],[w2,w21,w8,w0,w1,w4,w3],[w28,w2,w21,w0,w1,w4,w3],[w2,w21,w26,w0,w1,w4,w3],[w20,w2,w21,w0,w1,w4,w3],[w2,w21,w0,w1,w4,w3,w27],[w29,w2,w21,w0,w1,w4,w3],[w2,w21,w0,w6,w1,w4,w3],[w2,w21,w0,w6,w1,w3],[w2,w21,w0,w6,w4,w3],[w2,w21,w0,w6,w3],[w75,w2,w21,w0,w4,w3],[w2,w21,w0,w4,w3,w54],[w93,w2,w21,w0,w4,w3],[w47,w2,w21,w0,w1,w4,w3],[w2,w8,w0,w100,w1,w4,w3],[w2,w0,w100,w1,w4,w3],[w13,w8,w0,w30,w1,w4,w3],[w13,w0,w30,w1,w4,w3],[w28,w13,w2,w8,w0,w4,w3],[w13,w2,w53,w0,w1,w4,w3],[w88,w13,w2,w0,w1,w4,w3],[w13,w2,w8,w0,w1,w4,w18],[w13,w2,w0,w1,w4,w3,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_5 : LevelN true s30_T 6 s30_d_6_5 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 471 [17234700089756137140,13775932285401447921,12744955989500231953,500011741856345591,18180820855706148704,6934974725300884749,15697300760673321951,13576668285394352606,2440880895372755935,13852496100248796657,17757053260400662189,18303718544456532029,4465845713244079885,18180769178683641089,4701180852727193917,17591587228230161375,12699578120259662141,16105221843652383711,4466185306671806739,13599992631107248065,4464598711337328012,17303919595873202161,16111339177505971990,1006397145395097891,4466532007651823495,4773235110451319024,4567281095185243564,17727257934765899261,11618710979868663869,15142192599369782239,15697617419046352825,2584927776271880201,14371232500720055226,7133160709033180664,18312726603894629343,1386538932918809149,3692375701714619328,17303919604463317983,17668710999040956173,3737889796398211901,4465657538422897608,3737907486421737379,17639812350074895867,10884636472688501565,4890758622094811117,17384985032605570800,315309414578118582,17673214846921892063,4465657541545714749,11762829091294540916,12987801488611427295,4466801033770565049,6043817772050538419,16123799210693049840,4463074447162470995,3316148917939143749,12817282189166370564,1122590308262207234,6043553641360776964,10754015646934449655,17586275510764041567,17586346517824788237,14212792336693380157,5716158527743808479,100168825109869583,7196474457039463391,4463179647020162820,1018340718867111798,5998218782354007007,12974589138416190431,4464268163479232322,7196688699074273190,16088024717063348045,16086985274713570915,300381085070459251,6070276282478706692,2233872568098644191,4612657845013569345,17583249234931349088,449780405184508989,7439373014047945695,4463805583886611423,18047013983196374679,16129428744935814973,8349646487554225267,2288378383144861183,17402999452362620412,18071935487024506941,18234906932121258045,2159703987515811645,5140128194323]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_6 : List (List Nat) := [[w13,w2,w0,w1,w4,w18],[w345,w13,w2,w0,w1,w4,w3],[w71,w13,w2,w8,w0,w1,w4],[w13,w2,w8,w0,w69,w4,w3],[w13,w2,w8,w0,w6,w1,w3],[w13,w2,w8,w0,w6,w4,w3],[w13,w2,w8,w0,w6,w3],[w10,w13,w2,w8,w0,w1,w3],[w75,w13,w2,w8,w0,w4,w3],[w2,w475,w0,w1,w4,w3],[w13,w2,w0,w1,w58,w4,w3],[w13,w2,w0,w1,w58,w3],[w159,w2,w0,w1,w4,w3],[w13,w2,w0,w1,w92,w4,w3],[w13,w2,w0,w1,w92,w3],[w40,w28,w13,w2,w0,w4,w3],[w40,w13,w2,w0,w6,w4,w3],[w40,w13,w2,w0,w6,w3],[w111,w28,w2,w0,w1,w4,w3],[w34,w13,w2,w0,w1,w4,w3],[w13,w2,w0,w82,w1,w4,w3],[w13,w2,w0,w1,w4,w3,w83],[w114,w13,w2,w0,w1,w4,w3],[w28,w13,w2,w0,w6,w1,w3],[w10,w28,w13,w2,w0,w1,w3],[w39,w13,w2,w0,w1,w4,w3],[w20,w13,w2,w26,w0,w1,w3],[w13,w2,w0,w1,w4,w3,w89],[w140,w13,w2,w0,w1,w4,w3],[w13,w2,w26,w0,w6,w1,w3],[w13,w2,w41,w0,w1,w4,w3],[w13,w2,w0,w1,w4,w3,w70],[w90,w13,w2,w0,w1,w4,w3],[w20,w13,w2,w0,w6,w1,w3],[w29,w13,w2,w0,w1,w4,w27],[w13,w2,w0,w6,w1,w3,w27],[w10,w13,w2,w0,w1,w3,w27],[w13,w2,w0,w1,w4,w27,w54],[w13,w2,w0,w78,w1,w4,w3],[w13,w2,w0,w1,w101,w4,w3],[w29,w161,w2,w0,w1,w4,w3],[w161,w2,w0,w1,w4,w3],[w13,w2,w0,w122,w1,w4,w3],[w13,w2,w0,w1,w102,w4,w3],[w29,w13,w2,w0,w6,w1,w3],[w29,w10,w13,w2,w0,w1,w3],[w13,w0,w6,w1,w12,w4,w3],[w13,w0,w1,w12,w4,w3],[w13,w2,w0,w1,w16,w4,w3],[w23,w13,w2,w0,w1,w4,w3],[w13,w2,w0,w6,w1,w4,w7],[w13,w2,w0,w1,w4,w3,w7],[w13,w2,w0,w1,w4,w7],[w67,w13,w2,w0,w1,w4,w3],[w31,w13,w2,w0,w6,w1,w4],[w47,w13,w2,w0,w6,w1,w3],[w13,w0,w6,w1,w12,w3],[w13,w2,w53,w0,w6,w1,w3],[w13,w2,w0,w6,w1,w16,w3],[w23,w13,w2,w0,w6,w1,w3],[w34,w13,w2,w0,w6,w1,w3],[w13,w2,w0,w6,w1,w3,w7],[w13,w2,w0,w6,w1,w7],[w67,w13,w2,w0,w6,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_6 : LevelN true s30_T 6 s30_d_6_6 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 407 [8376129126351045599,9502481130704854852,9502533907313319754,8592292079180893293,9502414856230170847,12051052695821762046,17305149704671013931,4337823458378692669,4350545357210940383,4463511291826139180,329853243311251241,6430575685299663664,10655368550380114911,253291726779577032,17315623544667538399,17336044436507245590,17312005193078898749,328772798915807549,675551574333406704,689051039574852575,259306621188911876,17306207513508553200,16069021565636819261,4464841378081541267,10655425224465702819,3099496861396265310,16103627886380065759,16130645523856123760,4463824146135907331,3043856516986564788,17484063369520897878,18321733571319951421,17700236171518360125,4464227957516268605,4464936260473583178,4465217736631163157,13232665965839120010,8901995738597506546,4465890037296909679,11183068937973915546,15748806476754575260,15956178317305711810,13059863785085766659,16121581150003674612,12451788724700015699,17777606271007186692,16088744963040298301,12961284874785652387,6105725774209928256,2447067185534686175,5926156996424973813,16112643186175548571,10655240875799344467,12961078446637268466,12703315336925756914,11808163018098228722,17345119183316925936,6272933968901797133,13156104979015127088,4463810358979845890,17586103407951606923,2584856071909924729,17777606260716123832,12961156040423859517,14645138313248980466,4952758756945925087,4467203266497590239,7]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_7 : List (List Nat) := [[w31,w13,w2,w0,w6,w1],[w13,w2,w0,w134,w1,w4,w3],[w13,w2,w241,w0,w1,w4,w3],[w2,w476,w0,w1,w4,w3],[w13,w2,w49,w0,w1,w4,w3],[w13,w2,w49,w1,w4,w3],[w68,w13,w2,w0,w1,w4,w3],[w68,w13,w2,w1,w4,w3],[w13,w2,w0,w1,w43,w4,w3],[w13,w2,w0,w1,w43,w3],[w13,w2,w0,w63,w1,w4,w3],[w13,w2,w84,w0,w1,w4,w3],[w13,w2,w0,w91,w1,w4,w3],[w0,w30,w59,w1,w4,w3],[w28,w5,w0,w30,w1,w4,w3],[w5,w0,w30,w1,w4,w139,w3],[w88,w5,w0,w30,w1,w4,w3],[w5,w0,w30,w1,w4,w3,w18],[w5,w0,w30,w1,w4,w18],[w71,w5,w0,w30,w1,w4],[w132,w5,w8,w0,w1,w4,w3],[w5,w8,w0,w30,w6,w1,w3],[w5,w8,w0,w30,w6,w4,w3],[w5,w8,w0,w30,w6,w3],[w10,w5,w8,w0,w30,w1,w3],[w75,w5,w8,w0,w30,w4,w3],[w5,w0,w30,w1,w4,w42,w3],[w20,w5,w0,w30,w1,w4,w3],[w5,w0,w30,w1,w4,w3,w27],[w132,w5,w0,w1,w4,w3],[w5,w0,w30,w6,w1,w4,w3],[w5,w0,w30,w6,w1,w3],[w10,w5,w0,w30,w1,w4,w3],[w10,w5,w0,w30,w1,w3],[w5,w0,w30,w1,w4,w3,w74],[w47,w5,w0,w30,w1,w4,w3],[w2,w0,w59,w1,w4,w139,w3],[w88,w2,w0,w59,w1,w4,w3],[w2,w0,w59,w1,w4,w3,w18],[w2,w0,w59,w1,w4,w18],[w71,w2,w0,w59,w1,w4],[w2,w8,w0,w123,w1,w4,w3],[w2,w8,w0,w59,w6,w1,w3],[w2,w8,w0,w59,w6,w4,w3],[w2,w8,w0,w59,w6,w3],[w10,w2,w8,w0,w59,w1,w3],[w75,w2,w8,w0,w59,w4,w3],[w28,w2,w5,w0,w1,w4,w18],[w28,w2,w5,w8,w0,w6,w3],[w10,w28,w2,w5,w8,w0,w3],[w87,w28,w2,w8,w0,w4,w3],[w34,w2,w5,w8,w0,w4,w3],[w2,w5,w8,w0,w82,w4,w3],[w2,w5,w0,w1,w4,w3,w46],[w2,w5,w0,w1,w4,w46],[w10,w2,w5,w53,w0,w1,w3],[w2,w5,w0,w1,w4,w139,w18],[w71,w2,w5,w0,w1,w4,w139],[w2,w5,w8,w0,w6,w139,w3],[w2,w5,w8,w0,w15,w4,w3],[w88,w2,w5,w0,w1,w4,w18],[w88,w71,w2,w5,w0,w1,w4],[w88,w2,w5,w8,w0,w6,w3],[w477,w88,w2,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_7 : LevelN true s30_T 6 s30_d_6_7 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 430 [4995773545905566436,15254781653750680900,14080719885089455607,7418059700381353064,2584907529465139344,4908793829124345340,4463595640784471007,5369380375991943196,17581247965073110528,17293895000173444927,4464399481270839101,3980602498851151619,289290164937623952,16098328452095270707,2269814769263263072,2293727232350428664,16099310921009872380,10105510349166806979,1989533279593808368,16081841874437900299,16076178419485637571,5697484613891259587,14114259507999096305,16074742092089983263,487478432652925379,14717183307166110687,14114008819362422529,15266954573244134584,5430564834738257395,7871728940439876785,6885227539940184395,12483408430516485624,2144803040735919119,17296289734715251727,5754177219581960129,13636320795433431313,17416127702999433489,18290207826588422669,13889365197285425386,15266940005314805247,16072255259617255181,18290207944332050915,17646193223387852349,2234084485659417917,4463188443121573772,11497195027928408190,17312978474886905337,17619283009794453053,4466743783899074369,4464269359034130398,16094807287812644862,17934423874418049267,16077637363985010237,4335845893819336387,5425496280978993423,18388724216245711839,1030021659439943485,10511195146085593132,17494500893758714830,17594524584835578941,4463104871984521168,12627513095925137567,9858166261674871579,18371272831846446047,3386792681486108733,18234864885809838860,17564247346814193741,16083689905641589821,16649233675257106692,38182818752]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_8 : List (List Nat) := [[w2,w5,w0,w1,w4,w3,w478],[w346,w2,w5,w0,w1,w4,w3],[w88,w2,w5,w0,w6,w1,w3],[w10,w88,w2,w5,w0,w1,w3],[w2,w5,w8,w0,w6,w3,w18],[w5,w8,w0,w1,w4,w18,w76],[w2,w5,w8,w0,w6,w1,w18],[w2,w5,w8,w0,w6,w4,w18],[w2,w5,w8,w0,w6,w18],[w10,w2,w5,w8,w0,w1,w18],[w75,w2,w5,w8,w0,w4,w18],[w5,w0,w1,w4,w3,w18,w76],[w2,w5,w0,w1,w4,w18,w27],[w2,w5,w0,w1,w4,w18,w74],[w47,w2,w5,w0,w1,w4,w18],[w2,w5,w0,w1,w347,w4,w3],[w5,w0,w1,w4,w18,w76],[w2,w5,w0,w1,w4,w42,w18],[w20,w2,w5,w0,w1,w4,w18],[w2,w5,w49,w1,w4,w18],[w2,w5,w0,w6,w1,w4,w18],[w2,w5,w0,w6,w1,w18],[w10,w2,w5,w0,w1,w4,w18],[w10,w2,w5,w0,w1,w18],[w2,w5,w0,w78,w1,w4,w18],[w114,w2,w5,w0,w1,w4,w18],[w2,w5,w0,w1,w347,w4,w18],[w2,w5,w0,w1,w4,w18,w479],[w346,w2,w5,w0,w1,w4,w18],[w480,w2,w5,w0,w1,w4,w18],[w2,w5,w0,w1,w481,w4,w3],[w71,w2,w5,w8,w0,w6,w4],[w71,w2,w5,w8,w0,w6],[w163,w2,w5,w0,w4,w3],[w2,w5,w8,w0,w58,w4,w3],[w2,w5,w8,w0,w58,w3],[w312,w2,w5,w0,w1,w4,w3],[w2,w5,w8,w0,w6,w42,w3],[w2,w5,w0,w1,w313,w4,w3],[w20,w2,w5,w8,w0,w6,w3],[w2,w5,w8,w0,w6,w3,w27],[w5,w8,w0,w1,w12,w4,w3],[w2,w5,w8,w1,w16,w4,w3],[w2,w5,w8,w0,w1,w4,w7],[w10,w2,w5,w8,w0,w6,w3],[w5,w8,w0,w6,w1,w12,w3],[w24,w2,w8,w0,w6,w1,w3],[w2,w5,w0,w6,w15,w1,w3],[w2,w5,w8,w6,w1,w16,w3],[w23,w2,w5,w8,w6,w1,w3],[w2,w5,w8,w0,w6,w1,w7],[w5,w8,w0,w6,w12,w4,w3],[w24,w2,w8,w0,w6,w4,w3],[w2,w5,w8,w0,w16,w4,w3],[w2,w5,w8,w6,w16,w4,w3],[w23,w2,w5,w8,w6,w4,w3],[w2,w5,w8,w0,w6,w4,w7],[w31,w2,w5,w8,w0,w6,w4],[w2,w5,w8,w0,w6,w3,w74],[w47,w2,w5,w8,w0,w6,w3],[w5,w8,w0,w6,w12,w3],[w24,w2,w8,w0,w6,w3],[w2,w5,w8,w0,w6,w15,w3],[w2,w5,w0,w6,w15,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_8 : LevelN true s30_T 6 s30_d_6_8 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 472 [8863652372630143593,2382694882781034335,17780514815000591857,5612574875272040525,351018392153883871,5616240184273112311,351087591778738048,2018984481283761338,13692314032492531185,5404686785515033780,17572851011630777311,11258419714668683033,1302911989156240139,18424086101299908088,16099856248536514893,17804100884137637396,17948215709500641738,1174873319785210189,14625181263213694785,17429397016941774865,13511888829103059277,17424794178350424571,1503996018829660493,16076747718102659358,1085689525407973140,16125206586164830029,16087506530132163604,17411283335116616996,17373185176948209949,8236504354449875533,9389426969593843521,15055975892732956145,13684255589910050452,1270663742701506891,12804382388583128907,5616301154997914436,2656847519880793042,10655252302438367263,5615993890550121648,1391034107387650563,2543956997155189696,1239420025121487874,1504199094100160667,15267012856277372699,3809969844962749212,12827623036924677623,1503974199639490036,14403320382045068060,11618706621380678399,15267066663534911275,17487494671697764110,18095204776773923661,17425027971021550815,12758202942144631629,18380561638420176710,17385265671137522509,5619106809331394877,5616609194774409252,10655327937191206724,8736410727346359798,153049309501504443,10686466563086699324,10511300710001532747,15298160881988554233,6115607868272952543,5616363529163371216,6115647835848630144,17677999926089351443,5616239176297972765,9605598441423232885,17565094094077252831,16128601903081671997,5616002294000253780,16123535360748653525,17322215554040069716,16079625237789873741,13850343422778345427,5463515047057634483,6115640924776510687,7371817978666831344,9677670997688184959,18042792114382267615,7268584545984427597,17748121415742541308]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_9 : List (List Nat) := [[w34,w2,w5,w8,w0,w6,w3],[w2,w5,w8,w0,w6,w16,w3],[w2,w5,w8,w6,w16,w3],[w23,w2,w5,w8,w6,w3],[w2,w5,w8,w0,w6,w3,w7],[w2,w5,w8,w0,w6,w7],[w67,w2,w5,w8,w0,w6,w3],[w31,w2,w5,w8,w0,w6],[w2,w5,w8,w60,w1,w4,w3],[w10,w2,w113,w8,w0,w1,w3],[w10,w2,w5,w41,w0,w1,w3],[w10,w2,w5,w8,w60,w1,w3],[w10,w2,w5,w8,w56,w1,w3],[w2,w5,w8,w0,w311,w4,w3],[w2,w5,w8,w0,w134,w4,w3],[w482,w2,w5,w0,w1,w4,w3],[w103,w2,w5,w8,w1,w4,w3],[w2,w5,w8,w0,w106,w4,w3],[w2,w5,w483,w0,w1,w4,w3],[w2,w5,w8,w63,w1,w4,w3],[w484,w2,w5,w0,w1,w4,w3],[w2,w5,w26,w0,w1,w58,w3],[w2,w5,w0,w15,w69,w4,w3],[w2,w5,w0,w1,w58,w42,w3],[w2,w5,w0,w1,w485,w4,w3],[w55,w2,w5,w0,w1,w58,w3],[w2,w5,w41,w0,w69,w4,w3],[w20,w2,w5,w0,w1,w58,w3],[w232,w2,w0,w1,w58,w4,w3],[w232,w2,w0,w1,w58,w3],[w2,w5,w0,w1,w58,w16,w3],[w34,w2,w5,w0,w1,w58,w3],[w348,w2,w0,w1,w92,w4,w3],[w2,w5,w0,w1,w92,w42,w3],[w20,w2,w5,w0,w1,w92,w3],[w348,w2,w0,w1,w92,w3],[w28,w163,w2,w5,w0,w4,w3],[w40,w87,w28,w2,w0,w4,w3],[w40,w34,w2,w5,w0,w4,w3],[w40,w2,w5,w0,w82,w4,w3],[w40,w2,w5,w0,w6,w42,w3],[w40,w2,w5,w0,w15,w4,w3],[w40,w20,w2,w5,w0,w6,w3],[w2,w5,w0,w6,w81,w4,w3],[w40,w5,w0,w6,w12,w4,w3],[w40,w24,w2,w0,w6,w4,w3],[w40,w2,w5,w0,w16,w4,w3],[w40,w2,w5,w0,w6,w4,w7],[w2,w5,w0,w6,w81,w3],[w40,w5,w0,w6,w12,w3],[w40,w24,w2,w0,w6,w3],[w40,w2,w5,w0,w6,w16,w3],[w40,w34,w2,w5,w0,w6,w3],[w40,w2,w5,w0,w6,w7],[w28,w2,w0,w160,w1,w4,w3],[w87,w34,w2,w0,w1,w4,w3],[w87,w2,w0,w1,w4,w242,w3],[w197,w87,w2,w0,w1,w4,w3],[w87,w2,w0,w82,w1,w4,w3],[w87,w2,w0,w1,w4,w3,w83],[w114,w87,w2,w0,w1,w4,w3],[w87,w28,w2,w0,w6,w1,w3],[w10,w87,w28,w2,w0,w1,w3],[w28,w44,w5,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_9 : LevelN true s30_T 6 s30_d_6_9 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 388 [17668992651438879967,177012541429454669,16099592364111486780,2158760098146415732,8421572140124659540,10902649913414733303,18191410773236544735,5617313363993288781,12836583510725943255,6115689604777725428,598405088300977651,5473366621850389323,4746574439704223518,1423146561261030903,16113103148579419313,5618105154643293828,9574511236968931208,14433468928904207866,2199128638177174751,5620216218956221937,10727337152849698808,16069570106196839920,3809846587991307156,3809796887819525656,4463442498956377592,1253372079636345999,16133949892389654001,17564642037402039172,2656973207045680701,17574135395074236227,2656882866294309453,6790855844043218693,3955250657097815263,11044197589073293170,7587985997876113190,3397563949875146499,546306870558416651,5616147853482076975,14881907565866889,7587997126599237376,8740918631088082418,16071554724550841567,17604816146183091280,2162886724930211901,906595549417608415,1126445416241644767,5616582452632829633,5619247546072428563,10727514105276715753,13540439457180879039,181277912457028,5616017657372589825,1415501520883632938,16072237662871004383,16070432123031122084,2234086107143734948,17412287262234398202,11668837765366018209,17629989385562377716,8421627884228268877,14577582579931303411,16085254718792528353,17427327407597941924,2208135229005055067,17969561387278397585,18424256097388126059,17370208219098786637,16108001436781972301,17296002940420446641,5619562006391339805,28630843]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_10 : List (List Nat) := [[w28,w2,w5,w1,w16,w4,w3],[w28,w2,w5,w41,w0,w4,w3],[w28,w2,w5,w0,w1,w4,w32],[w34,w2,w5,w0,w1,w242,w3],[w34,w2,w5,w0,w82,w1,w3],[w34,w44,w5,w0,w1,w4,w3],[w108,w34,w2,w0,w1,w4,w3],[w34,w2,w5,w1,w16,w4,w3],[w34,w2,w5,w41,w0,w4,w3],[w34,w2,w5,w0,w1,w4,w32],[w2,w5,w0,w1,w4,w3,w32],[w2,w5,w0,w1,w4,w32],[w349,w2,w5,w0,w1,w4,w3],[w34,w2,w5,w0,w130,w1,w4],[w34,w2,w5,w26,w0,w1,w3],[w55,w34,w2,w5,w0,w1,w3],[w10,w34,w2,w5,w0,w1,w3],[w28,w2,w5,w60,w1,w4,w3],[w28,w2,w5,w0,w15,w4,w3],[w197,w2,w5,w0,w82,w1,w3],[w2,w0,w82,w486,w1,w4,w3],[w2,w5,w0,w82,w1,w42,w3],[w20,w2,w5,w0,w82,w1,w3],[w2,w5,w0,w1,w4,w3,w487],[w488,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w82,w6,w1,w3],[w10,w2,w5,w0,w82,w1,w3],[w114,w2,w5,w0,w1,w4,w83],[w289,w2,w0,w1,w4,w3,w83],[w2,w5,w0,w1,w4,w83,w27],[w2,w5,w0,w1,w4,w83,w74],[w2,w5,w0,w1,w489,w4,w3],[w28,w2,w5,w0,w78,w4,w3],[w114,w2,w5,w0,w78,w4,w3],[w2,w5,w0,w1,w490,w4,w3],[w28,w5,w0,w1,w12,w4,w3],[w23,w28,w2,w5,w1,w4,w3],[w28,w2,w5,w0,w1,w4,w7],[w10,w28,w2,w5,w0,w6,w3],[w2,w5,w0,w6,w121,w1,w3],[w28,w5,w0,w6,w1,w12,w3],[w28,w24,w2,w0,w6,w1,w3],[w28,w2,w5,w6,w1,w16,w3],[w23,w28,w2,w5,w6,w1,w3],[w28,w2,w5,w0,w6,w1,w7],[w28,w2,w5,w56,w1,w4,w3],[w10,w39,w2,w5,w0,w1,w3],[w10,w28,w2,w113,w0,w1,w3],[w10,w28,w2,w5,w60,w1,w3],[w10,w28,w2,w5,w56,w1,w3],[w491,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w492,w1,w4,w3],[w28,w2,w5,w205,w1,w4,w3],[w28,w103,w2,w5,w1,w4,w3],[w493,w2,w5,w0,w1,w4,w3],[w494,w2,w5,w0,w1,w4,w3],[w28,w2,w5,w63,w1,w4,w3],[w28,w2,w5,w84,w1,w4,w3],[w2,w0,w124,w1,w198,w4,w3],[w39,w2,w0,w124,w1,w4,w3],[w2,w0,w124,w1,w4,w3,w89],[w2,w26,w0,w233,w1,w4,w3],[w2,w26,w0,w124,w6,w1,w3],[w10,w2,w26,w0,w124,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_10 : LevelN true s30_T 6 s30_d_6_10 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 169 [3120419174510955515,16099046989118158047,16112108014102509492,5620392140808780468,16130572251135532923,16108054188373556916,16104226712623906740,16098410554079443521,5617591682562126532,14186284048032522060,10110009163458887158,8001519589810357471,8064625273936236018,16103465730057756450,16082548951282817732,16113251505390091716,194382711615257796,2159769624194113291,8027960022009951412,5617875624438837426,16069847256907702268,3152794274327367620,4890642348784100319,7729498377373482937,1064221686699144415,7569173456121552763,6980333610325336687,7582851168517049853,15339046260843011899,17306574644108563652,64282546]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_11 : List (List Nat) := [[w2,w5,w26,w0,w6,w198,w3],[w39,w20,w2,w5,w0,w1,w3],[w39,w2,w5,w26,w0,w6,w3],[w321,w39,w2,w0,w1,w4,w3],[w34,w39,w2,w5,w0,w1,w3],[w2,w5,w0,w1,w4,w3,w290],[w495,w2,w5,w0,w1,w4,w3],[w39,w2,w5,w0,w1,w42,w3],[w39,w2,w5,w0,w6,w1,w3],[w39,w2,w5,w0,w6,w4,w3],[w39,w2,w5,w0,w6,w3],[w75,w39,w2,w5,w0,w4,w3],[w39,w2,w5,w0,w4,w3,w54],[w93,w39,w2,w5,w0,w4,w3],[w80,w20,w2,w26,w0,w1,w3],[w2,w5,w41,w26,w0,w1,w3],[w2,w5,w0,w6,w1,w3,w89],[w10,w2,w5,w0,w1,w3,w89],[w2,w5,w0,w1,w4,w89,w54],[w2,w5,w0,w496,w1,w4,w3],[w47,w2,w5,w0,w1,w4,w89],[w2,w5,w0,w322,w1,w4,w3],[w140,w2,w5,w0,w6,w1,w3],[w140,w10,w2,w5,w0,w1,w3],[w112,w2,w5,w0,w1,w3],[w2,w5,w26,w0,w15,w1,w3],[w2,w5,w26,w0,w15,w3],[w5,w26,w0,w1,w12,w4,w3],[w2,w5,w26,w1,w16,w4,w3],[w2,w5,w26,w0,w1,w4,w7],[w5,w26,w0,w6,w1,w12,w3],[w24,w2,w26,w0,w6,w1,w3],[w2,w5,w26,w0,w1,w16,w3],[w2,w5,w26,w6,w1,w16,w3],[w23,w2,w5,w26,w6,w1,w3],[w2,w5,w26,w0,w6,w1,w7],[w31,w2,w5,w26,w0,w6,w1],[w2,w5,w26,w0,w497,w1,w3],[w2,w5,w26,w0,w60,w1,w3],[w2,w5,w26,w134,w1,w4,w3],[w498,w2,w5,w0,w1,w4,w3],[w68,w2,w5,w26,w1,w4,w3],[w2,w5,w26,w0,w1,w43,w3],[w2,w5,w26,w63,w1,w4,w3],[w2,w5,w0,w15,w4,w3,w27],[w2,w5,w0,w1,w101,w42,w3],[w104,w2,w5,w0,w1,w4,w27],[w29,w2,w5,w0,w15,w4,w3],[w5,w0,w6,w1,w12,w42,w3],[w24,w2,w0,w6,w1,w42,w3],[w499,w2,w5,w0,w6,w1,w3],[w2,w5,w0,w6,w1,w42,w7],[w31,w2,w5,w0,w6,w1,w42],[w104,w2,w5,w0,w6,w1,w3],[w5,w0,w15,w1,w65,w4,w3],[w96,w2,w0,w15,w1,w4,w3],[w2,w5,w0,w15,w1,w4,w37],[w2,w5,w0,w1,w4,w3,w37],[w2,w5,w0,w1,w4,w37],[w350,w2,w5,w0,w1,w4,w3],[w98,w2,w5,w0,w15,w1,w4],[w2,w5,w0,w15,w4,w3,w54],[w93,w2,w5,w0,w15,w4,w3],[w5,w0,w15,w65,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_11 : LevelN true s30_T 6 s30_d_6_11 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 285 [4417457104146580703,5618155687521998047,2782171097407025789,17450051991065415154,9286176956588469581,14793744937606008311,16078470232938501343,1030754080404668116,5616803332221696191,16492004049368178494,17922636313614241270,16079750892055137869,1984650234894874068,197002655796606987,16126913010923884018,14555322694507560420,17856507875104384223,5444093221822996301,17578920639798564063,6867410971400658711,16104676505874265311,12632017081027393780,2086538022273474555,16072771883933422815,12987817228075994836,14721704184126524912,2100054972696494003,16073635001584182495,7575756396416259812,2946725307950776098,423092478070949617,9217761163302264627,6770052633943055106,7728792871986585408,17426201539262571743,423162846655143897,17871936969902075383,17586436515123138653,12708580604285771869,423210505104786911,12708593024692674040,9157189542237636063,12688293721230173407,17372036482241826993,16082739080187552093,1576184806959346709,9321878477040868853,10474805229499913439,13332308269290167227,1653629298713943893,1224644431068488927,13933565163312125407,1576208596205690739,1323477910978387454,17641957443810307373,3629323119202489933,2729028670698300895,5]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_12 : List (List Nat) := [[w96,w2,w0,w15,w4,w3],[w2,w5,w0,w15,w16,w4,w3],[w34,w2,w5,w0,w15,w4,w3],[w2,w5,w0,w15,w4,w3,w37],[w2,w5,w0,w15,w4,w37],[w350,w2,w5,w0,w15,w4,w3],[w98,w2,w5,w0,w15,w4],[w2,w5,w49,w1,w4,w42,w3],[w68,w2,w5,w1,w4,w42,w3],[w2,w5,w0,w1,w43,w42,w3],[w2,w5,w0,w1,w4,w291,w3],[w2,w5,w0,w500,w1,w4,w3],[w501,w2,w0,w121,w1,w4,w3],[w20,w2,w5,w0,w121,w1,w3],[w2,w5,w0,w1,w4,w3,w292],[w502,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w6,w1,w3,w133],[w2,w5,w0,w1,w4,w133,w54],[w2,w5,w0,w325,w1,w4,w3],[w20,w112,w2,w5,w0,w1,w3],[w55,w80,w20,w2,w0,w1,w3],[w55,w2,w5,w41,w0,w1,w3],[w2,w5,w0,w6,w503,w1,w3],[w55,w5,w0,w6,w1,w12,w3],[w55,w24,w2,w0,w6,w1,w3],[w55,w2,w5,w0,w1,w16,w3],[w55,w2,w5,w0,w6,w1,w7],[w55,w31,w2,w5,w0,w6,w1],[w2,w5,w0,w1,w4,w504,w3],[w55,w68,w2,w5,w1,w4,w3],[w55,w2,w5,w0,w1,w43,w3],[w20,w2,w0,w107,w1,w4,w3],[w80,w34,w2,w0,w1,w4,w3],[w80,w2,w0,w1,w136,w4,w3],[w199,w80,w2,w0,w1,w4,w3],[w80,w2,w41,w0,w1,w4,w3],[w80,w2,w0,w1,w4,w3,w70],[w90,w80,w2,w0,w1,w4,w3],[w80,w20,w2,w0,w6,w1,w3],[w10,w80,w20,w2,w0,w1,w3],[w20,w44,w5,w0,w1,w4,w3],[w20,w2,w5,w1,w16,w4,w3],[w20,w2,w5,w0,w1,w4,w32],[w34,w2,w5,w0,w136,w4,w3],[w20,w2,w5,w0,w6,w136,w3],[w20,w2,w5,w134,w1,w4,w3],[w199,w2,w5,w41,w0,w4,w3],[w20,w2,w5,w41,w0,w6,w3],[w2,w41,w0,w326,w1,w4,w3],[w2,w5,w53,w41,w0,w1,w3],[w2,w5,w0,w1,w4,w3,w293],[w505,w2,w5,w0,w1,w4,w3],[w2,w5,w41,w0,w6,w1,w3],[w2,w5,w41,w0,w6,w4,w3],[w2,w5,w41,w0,w6,w3],[w75,w2,w5,w41,w0,w4,w3],[w90,w2,w5,w0,w1,w4,w70],[w294,w2,w0,w1,w4,w3,w70],[w2,w5,w0,w1,w4,w70,w27],[w2,w5,w0,w6,w1,w3,w70],[w10,w2,w5,w0,w1,w3,w70],[w2,w5,w0,w1,w4,w70,w54],[w2,w5,w0,w506,w1,w4,w3],[w47,w2,w5,w0,w1,w4,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_12 : LevelN true s30_T 6 s30_d_6_12 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 272 [17010366435095015695,6769208280481313807,2728993486398676977,17923030053330832888,17076556847296516701,5598640586800099599,15863331399775883244,8439179615865740795,2729077324058192973,16078516921168690142,12389743281823416101,13341314882867443167,5617455343238773691,16101316404826848143,13511746643348405860,15830974969025213919,2160098204016573403,2448310987505360685,17748107924167586335,1576143381208953375,16280707670216737322,11119914193747973599,16108016050288403238,2781907216060251876,800300660385078770,17536452031392472563,16492074029032687071,17496655194349592062,17456225600248157277,15223820110833872157,16280780874299088712,5711793563065375632,2160519318647102970,16139643283160031099,17889950938961073989,5034939681733297421,16110605068353527556,779649431429405137,1005786918635373535,5034906039741701957,18114706934981434634,5034870855436721931,16071975214451646221,6772927715726982469,386745818590974612,13358289274397347314,6769630617376513794,17534166055765925669,6187758275022243165,8457189255551475184,6769440846069126623,6187881420469690277,861627859182046717,8863473152768893407,3139065175192175]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_13 : List (List Nat) := [[w20,w2,w5,w63,w1,w4,w3],[w20,w2,w5,w0,w1,w101,w3],[w90,w2,w5,w63,w1,w4,w3],[w2,w5,w0,w327,w1,w4,w3],[w90,w2,w5,w0,w1,w101,w3],[w90,w2,w5,w0,w6,w1,w3],[w90,w10,w2,w5,w0,w1,w3],[w20,w5,w0,w1,w12,w4,w3],[w23,w20,w2,w5,w1,w4,w3],[w20,w2,w5,w0,w1,w4,w7],[w20,w5,w0,w6,w1,w12,w3],[w20,w24,w2,w0,w6,w1,w3],[w20,w2,w5,w6,w1,w16,w3],[w23,w20,w2,w5,w6,w1,w3],[w20,w2,w5,w0,w6,w1,w7],[w31,w20,w2,w5,w0,w6,w1],[w20,w507,w2,w5,w0,w1,w3],[w20,w2,w5,w241,w1,w4,w3],[w243,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w295,w1,w4,w3],[w20,w2,w5,w49,w1,w4,w3],[w20,w68,w2,w5,w1,w4,w3],[w20,w2,w5,w0,w1,w43,w3],[w20,w2,w5,w84,w1,w4,w3],[w29,w2,w5,w0,w6,w1,w27],[w29,w10,w2,w5,w0,w1,w27],[w5,w0,w1,w12,w4,w3,w27],[w2,w5,w0,w1,w4,w27,w7],[w2,w5,w0,w351,w1,w4,w3],[w2,w5,w0,w1,w4,w3,w135],[w167,w2,w5,w0,w1,w4,w3],[w10,w2,w5,w0,w6,w3,w27],[w2,w5,w0,w6,w78,w4,w3],[w2,w5,w0,w6,w1,w101,w3],[w5,w0,w6,w1,w12,w3,w27],[w24,w2,w0,w6,w1,w3,w27],[w2,w5,w0,w6,w1,w27,w7],[w2,w5,w0,w351,w6,w1,w3],[w2,w5,w0,w6,w1,w3,w135],[w349,w2,w5,w0,w6,w1,w3],[w167,w2,w5,w0,w6,w1,w3],[w2,w5,w0,w6,w78,w3,w27],[w2,w5,w0,w6,w78,w3],[w2,w5,w60,w1,w4,w3,w27],[w2,w5,w56,w1,w4,w3,w27],[w2,w5,w0,w1,w4,w95,w27],[w2,w5,w0,w1,w4,w3,w352],[w2,w5,w0,w1,w4,w234,w3],[w10,w2,w5,w0,w1,w101,w3],[w10,w2,w113,w0,w1,w3,w27],[w10,w2,w5,w60,w1,w3,w27],[w10,w2,w5,w56,w1,w3,w27],[w10,w2,w5,w0,w1,w95,w27],[w10,w2,w5,w0,w1,w3,w352],[w10,w2,w5,w0,w1,w234,w3],[w2,w5,w0,w78,w4,w27,w54],[w5,w0,w1,w194,w4,w3,w27],[w5,w0,w78,w1,w194,w4,w3],[w508,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w1,w101,w3,w353],[w328,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w165,w4,w3,w27],[w90,w354,w2,w5,w0,w1,w3],[w2,w120,w0,w122,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_13 : LevelN true s30_T 6 s30_d_6_13 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 182 [2359417671606382703,12712326776414887410,6768910425516797961,16139709460168171413,1255179753340349013,3266762371205191135,10819368081892641563,17577588582670790690,16078648975035342593,17834449931358023781,7340711906801948253,7340663286963527154,17754842448278052677,18321733477267961437,13140924314698094173,16073294241435772383,12742475489642149477,11262937887891505714,13140939001224638507,6769321860780746207,7340661088657150215,5616488317122056746,16079924310379983122,3989611228957913957,6295455472995825119,5616195253989432819,6770728690559873378,6771291642107130487,681696562683704167]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_14 : List (List Nat) := [[w2,w120,w0,w1,w4,w200,w3],[w2,w120,w0,w1,w102,w4,w3],[w29,w2,w224,w0,w1,w4,w3],[w29,w2,w187,w0,w1,w4,w3],[w29,w2,w120,w0,w6,w1,w3],[w29,w10,w2,w120,w0,w1,w3],[w509,w2,w0,w122,w1,w4,w3],[w2,w5,w0,w355,w1,w4,w3],[w510,w2,w5,w0,w1,w4,w3],[w511,w2,w0,w1,w102,w4,w3],[w329,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w6,w1,w102,w3],[w10,w2,w5,w0,w1,w102,w3],[w2,w5,w0,w162,w1,w4,w3],[w29,w5,w0,w1,w12,w4,w3],[w29,w2,w5,w0,w1,w4,w7],[w29,w10,w2,w5,w0,w6,w3],[w512,w2,w5,w0,w6,w1,w3],[w2,w5,w0,w6,w162,w1,w3],[w149,w2,w5,w0,w6,w1,w3],[w2,w5,w0,w355,w6,w1,w3],[w29,w5,w0,w6,w1,w12,w3],[w29,w24,w2,w0,w6,w1,w3],[w29,w2,w5,w0,w6,w1,w7],[w188,w2,w5,w0,w1,w4,w3],[w29,w2,w5,w60,w1,w4,w3],[w10,w188,w2,w5,w0,w1,w3],[w296,w10,w2,w5,w0,w1,w3],[w29,w10,w2,w113,w0,w1,w3],[w29,w10,w2,w5,w60,w1,w3],[w29,w10,w2,w5,w56,w1,w3],[w24,w0,w6,w1,w12,w4,w3],[w24,w0,w1,w12,w4,w3],[w115,w0,w6,w1,w12,w4,w3],[w5,w53,w0,w1,w12,w4,w3],[w5,w0,w1,w12,w16,w4,w3],[w23,w5,w0,w1,w12,w4,w3],[w34,w5,w0,w1,w12,w4,w3],[w5,w0,w6,w1,w12,w4,w7],[w5,w0,w1,w12,w4,w3,w7],[w5,w0,w1,w12,w4,w7],[w67,w5,w0,w1,w12,w4,w3],[w31,w5,w0,w6,w1,w12,w4],[w31,w5,w0,w1,w12,w4],[w10,w5,w0,w6,w1,w12,w3],[w10,w5,w0,w6,w12,w3],[w73,w5,w0,w6,w1,w4,w3],[w5,w0,w6,w1,w12,w3,w74],[w47,w5,w0,w6,w1,w12,w3],[w10,w5,w0,w1,w12,w3],[w73,w5,w0,w1,w4,w3],[w47,w5,w0,w1,w12,w4,w3],[w2,w0,w52,w6,w1,w4,w3],[w24,w2,w53,w0,w1,w4,w3],[w24,w2,w0,w1,w16,w4,w3],[w23,w24,w2,w0,w1,w4,w3],[w34,w24,w2,w0,w1,w4,w3],[w24,w2,w0,w6,w1,w4,w7],[w24,w2,w0,w1,w4,w3,w7],[w24,w2,w0,w1,w4,w7],[w67,w24,w2,w0,w1,w4,w3],[w31,w24,w2,w0,w6,w1,w4],[w31,w24,w2,w0,w1,w4],[w10,w24,w2,w0,w6,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_14 : LevelN true s30_T 6 s30_d_6_14 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 384 [10788194746055161311,16110876021327617524,251925256898214517,17766895940081259647,16080502098509784870,17847984529578069109,4903840119706453533,10445044762954937451,16491903319625364656,16080958309942640123,3098754079856991605,12612807516309190111,2157879389443284471,17997756126966606790,13790549713423079034,17850385492503289607,17632589739982845789,602901809895174231,12935990869159413215,13380205488927275449,17761921087288768969,9646429278780020829,16071579630367694326,13127414194288712069,18186343438969133488,2055295035333720157,18340310284565841375,2061258322099645245,16586176957166687711,18010703228570801631,16089494457147144541,17421776995038919075,1771567295787465053,17568970815198469211,16086323050502110013,4429393535285059426,9646429593075885023,10799362469708520948,3310158464437595415,9646667924543758087,6768919611018141170,1123049525919211512,5421757624823528715,115703351795029471,3310145919438071263,1950353512901763095,4464141538719620891,17547676787501555642,16117061396035738205,17946657460375646788,5358707025377276221,11952318519112476127,629694687001042694,6769062376158384333,4950931486419055770,13429158676446348767,9208275718035493855,13165048514732557318,17662639811217145334,18040855777096227421,16134991970631202271,16091172212450442835,5674170678886519173,5249179174584552734,6768989808301637678,1274]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_15 : List (List Nat) := [[w10,w24,w2,w0,w6,w3],[w24,w2,w0,w6,w1,w3,w74],[w47,w24,w2,w0,w6,w1,w3],[w5,w0,w62,w6,w1,w4,w3],[w2,w5,w0,w6,w1,w4,w46],[w2,w5,w53,w1,w16,w4,w3],[w2,w5,w53,w0,w1,w4,w7],[w31,w2,w5,w53,w0,w1,w4],[w10,w2,w5,w53,w0,w6,w3],[w2,w5,w0,w1,w16,w4,w7],[w31,w2,w5,w0,w1,w16,w4],[w10,w2,w5,w0,w6,w16,w3],[w196,w2,w0,w1,w16,w4,w3],[w10,w2,w5,w0,w1,w16,w3],[w189,w2,w5,w0,w1,w4,w3],[w23,w34,w2,w5,w1,w4,w3],[w23,w2,w5,w0,w1,w4,w7],[w23,w31,w2,w5,w0,w1,w4],[w10,w23,w2,w5,w0,w6,w3],[w2,w5,w0,w1,w4,w3,w201],[w10,w23,w2,w5,w0,w1,w3],[w44,w5,w0,w6,w1,w4,w3],[w2,w5,w0,w6,w1,w4,w32],[w34,w2,w5,w0,w1,w4,w7],[w31,w34,w2,w5,w0,w1,w4],[w10,w34,w2,w5,w0,w6,w3],[w67,w2,w5,w0,w1,w4,w7],[w10,w2,w5,w0,w6,w3,w7],[w2,w5,w0,w6,w1,w7,w74],[w47,w2,w5,w0,w6,w1,w7],[w5,w0,w6,w1,w4,w7,w33],[w66,w2,w0,w6,w1,w4,w7],[w10,w2,w5,w0,w6,w1,w7],[w10,w2,w5,w0,w6,w7],[w2,w5,w0,w6,w1,w43,w7],[w5,w0,w1,w4,w3,w7,w33],[w66,w2,w0,w1,w4,w3,w7],[w79,w2,w5,w0,w1,w4,w3],[w47,w2,w5,w0,w1,w4,w7],[w5,w0,w1,w4,w7,w33],[w66,w2,w0,w1,w4,w7],[w2,w5,w129,w0,w1,w4,w7],[w2,w5,w0,w1,w4,w7,w135],[w149,w2,w5,w0,w1,w4,w7],[w79,w2,w5,w0,w1,w4,w7],[w10,w2,w5,w0,w1,w7],[w2,w5,w0,w106,w1,w4,w7],[w2,w5,w0,w1,w43,w4,w7],[w2,w5,w0,w1,w43,w7],[w85,w5,w0,w6,w1,w4,w3],[w2,w5,w0,w6,w91,w4,w3],[w67,w10,w2,w5,w0,w6,w3],[w67,w85,w5,w0,w1,w4,w3],[w2,w5,w0,w128,w1,w4,w3],[w67,w2,w5,w0,w91,w4,w3],[w10,w31,w2,w5,w0,w6],[w2,w5,w0,w60,w6,w1,w3],[w2,w5,w56,w0,w6,w1,w3],[w2,w5,w56,w0,w6,w3],[w2,w5,w205,w0,w6,w1,w3],[w103,w2,w5,w0,w6,w1,w3],[w2,w5,w0,w63,w6,w1,w3],[w2,w5,w84,w0,w6,w1,w3],[w47,w2,w5,w0,w6,w91,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_15 : LevelN true s30_T 6 s30_d_6_15 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 446 [17946563295074365440,17946563662691295120,17834055916283355024,1093070669968530269,16070600450140734532,4465519001704724405,12348300312846211931,18209706582566745567,16135093408206150493,14258392002310117043,17612199036685409776,16085835309545106525,5617551535071163589,13105203400897060640,14258321014679330591,6769400129652973333,17327368633531179884,12894104386762301328,6771636168449011186,6772132767127510300,10445169362776460684,16082489688683705840,11952461455534702450,14726198708496260600,18196196075742545375,16112293905833131101,17498137605978321365,6770253703212551261,15374124049039220541,10443863778900332024,4421959608555460063,7880728147498751455,1258391165615737215,15735006270558033375,15411055945781466591,15411152302138674874,1699509929311067979,13775945930223803892,9646448638031883185,1035259285857983999,16081894622449497743,16090901854042407909,17371463343002221781,13105265314230274397,1256044648027220800,6771850194724099551,10426312832980475774,9430268346300835574,14928864205009214968,18223217664379839967,16140441463902166621,1366243373855142133,12759066484215340529,17716997568004486838,9177770779386070710,6770211365802336235,13789446374734819759,17418593755729737396,6770797126275243869,1366243326549081055,4692458200233640671,16076654147106567647,30957510470148085,1183867307654671169,4689593211646074353,1954027832128702175,15798051149910588683,12961151949387191775,813937879719944369,4764539953893201375,6772205344223261215,12877444196581896601,495117448103457282,17635749653471243765,8101407925824348269,495147793660115583,13170178023296294393,7926007549234929140,11560162085106101056,17961726719257232607,13021475384132254029,4]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_16 : List (List Nat) := [[w2,w5,w0,w6,w91,w3],[w24,w0,w6,w1,w12,w3],[w115,w0,w6,w1,w12,w3],[w5,w53,w0,w6,w1,w12,w3],[w5,w0,w6,w1,w12,w16,w3],[w23,w5,w0,w6,w1,w12,w3],[w34,w5,w0,w6,w1,w12,w3],[w5,w513,w0,w6,w1,w12,w3],[w514,w5,w0,w6,w1,w12,w3],[w5,w0,w6,w1,w12,w3,w7],[w5,w0,w6,w1,w12,w7],[w67,w5,w0,w6,w1,w12,w3],[w31,w5,w0,w6,w1,w12],[w73,w5,w0,w6,w1,w12,w3],[w73,w5,w0,w6,w1,w3],[w2,w0,w52,w6,w1,w3],[w24,w2,w53,w0,w6,w1,w3],[w24,w2,w0,w6,w1,w16,w3],[w23,w24,w2,w0,w6,w1,w3],[w34,w24,w2,w0,w6,w1,w3],[w24,w2,w0,w6,w1,w3,w7],[w24,w2,w0,w6,w1,w7],[w67,w24,w2,w0,w6,w1,w3],[w31,w24,w2,w0,w6,w1],[w5,w53,w0,w62,w6,w1,w3],[w5,w0,w62,w6,w1,w3],[w2,w53,w0,w152,w6,w1,w3],[w23,w2,w5,w53,w6,w1,w3],[w34,w2,w5,w53,w0,w1,w3],[w39,w2,w5,w53,w0,w6,w3],[w2,w5,w53,w0,w6,w1,w46],[w2,w5,w0,w6,w1,w3,w46],[w2,w5,w0,w6,w1,w46],[w203,w2,w5,w53,w0,w6,w1],[w2,w5,w53,w0,w1,w16,w3],[w2,w5,w53,w6,w1,w16,w3],[w2,w5,w53,w0,w6,w1,w7],[w31,w2,w5,w53,w0,w6,w1],[w196,w2,w0,w6,w1,w16,w3],[w23,w2,w5,w0,w1,w16,w3],[w34,w2,w5,w6,w1,w16,w3],[w2,w5,w0,w6,w1,w16,w7],[w31,w2,w5,w0,w6,w1,w16],[w2,w5,w0,w6,w15,w16,w3],[w189,w2,w5,w0,w6,w1,w3],[w23,w2,w515,w0,w6,w1,w3],[w2,w5,w0,w6,w1,w3,w201],[w23,w34,w2,w5,w0,w1,w3],[w23,w34,w2,w5,w6,w1,w3],[w23,w2,w5,w0,w6,w1,w7],[w23,w31,w2,w5,w0,w6,w1],[w34,w44,w5,w0,w6,w1,w3],[w44,w5,w0,w6,w1,w3],[w108,w34,w2,w0,w6,w1,w3],[w34,w2,w5,w41,w0,w6,w3],[w34,w2,w5,w0,w6,w1,w32],[w2,w5,w0,w6,w1,w3,w32],[w2,w5,w0,w6,w1,w32],[w34,w2,w5,w0,w130,w6,w1],[w34,w2,w5,w0,w6,w1,w7],[w31,w34,w2,w5,w0,w6,w1],[w5,w0,w6,w1,w3,w7,w33],[w66,w2,w0,w6,w1,w3,w7],[w2,w5,w129,w0,w6,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_16 : LevelN true s30_T 6 s30_d_6_16 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 533 [17601917680385828319,1717524171296828253,6142340001276036831,4962856404408230879,5214590600356711933,18063885801204670208,2236540512257433709,5620286584550157813,1648036826034069354,698927518436126193,7925543615503537887,2688079088952668497,10583180744320898271,16112475754907921912,43654008404046677,12689198574298067099,14496506770419031065,18160448569284957919,16132296281981702509,5616031478601085206,10799623513928163141,1279315167743319575,17569630194179841041,5616576833342525549,2800958668346880341,7922114302682461137,16086081515744787490,9682160191318072838,7922290713104571889,2801194016881172400,17737109727570211508,16110868979012044109,17809166967799413156,16112276361931891005,17881225091411210787,7196561361737912941,2801025997718318586,6115837696635042635,16077015851833052670,14010118087409269859,2801042322602941936,8205363236956421622,17777594537085136382,17749776208199647853,2801169071729866301,454284355406360063,5739239291687183583,16135108141189918196,15627125965131038835,4464348456203480567,17588331121702526743,303675436875131741,17813670994250118879,16110341204874361133,13024395689712286246,18137649036042158084,3954111467190935490,16137362767859641843,6795353297360121926,3953919052538634018,4930867530386664959,17746116999839565535,17385141370370327661,1648053341497788445,13001322881594191349,18250520574716584671,5404387715164648045,16073628880064601931,17587803328579764211,5405847870901277805,6259808103736729595,17534447693936684530,16092889739675266637,17364611661537549622,3310886755462260557,16080759839961860890,6655754502729844642,16108611306539214047,16112241133577174644,2645078490234091350,9614619090354899887,7922627095066763083,13068867579401947909,11920463764200862827,11736119079525844191,6259921490854563327,17685070960829754876,3310258838308977916,2800999746891079435,526341730404298236,7925262136500790495,3311877315287768902,7412860587751169835,7924478129554194359,7412844095193145254,7412825334594563580,17757128554868796925,2118626511906961119,3098753721189958111,17543454758909974239,16093452678287279981,4465168259241342582,8421616326781886240,12415846748126858737,16115689211857133329,12976109538190948804,4421960162617941494,16108603281641854687,1648055399442799957,7925058670379790346,16069612574811127207,311283]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_17 : List (List Nat) := [[w79,w2,w5,w0,w6,w1,w3],[w67,w2,w5,w0,w6,w1,w7],[w5,w0,w6,w1,w7,w33],[w66,w2,w0,w6,w1,w7],[w2,w5,w129,w0,w6,w1,w7],[w2,w5,w0,w6,w1,w7,w135],[w149,w2,w5,w0,w6,w1,w7],[w79,w2,w5,w0,w6,w1,w7],[w2,w5,w0,w6,w106,w1,w7],[w516,w2,w5,w0,w6,w1,w7],[w67,w85,w5,w0,w6,w1,w3],[w85,w5,w0,w6,w1,w3],[w2,w5,w0,w128,w6,w1,w3],[w2,w5,w214,w0,w6,w1,w3],[w67,w2,w5,w0,w6,w91,w3],[w517,w239,w2,w0,w1,w4,w3],[w2,w0,w60,w356,w1,w4,w3],[w190,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w1,w4,w3,w204],[w144,w2,w5,w0,w1,w4,w3],[w10,w2,w5,w0,w63,w1,w3],[w10,w2,w5,w84,w0,w1,w3],[w10,w225,w2,w0,w1,w3],[w2,w5,w56,w0,w60,w1,w3],[w10,w2,w0,w60,w356,w1,w3],[w190,w10,w2,w5,w0,w1,w3],[w10,w2,w56,w0,w518,w1,w3],[w10,w2,w5,w0,w1,w3,w204],[w10,w2,w5,w178,w0,w1,w3],[w10,w144,w2,w5,w0,w1,w3],[w2,w0,w134,w519,w1,w4,w3],[w226,w2,w5,w0,w1,w4,w3],[w5,w49,w307,w1,w4,w3],[w2,w49,w297,w1,w4,w3],[w2,w5,w49,w1,w4,w298,w3],[w226,w2,w5,w49,w1,w4,w3],[w357,w68,w2,w0,w1,w4,w3],[w2,w5,w358,w0,w1,w4,w3],[w357,w68,w2,w1,w4,w3],[w243,w68,w2,w5,w1,w4,w3],[w68,w2,w5,w1,w4,w520,w3],[w521,w68,w2,w5,w1,w4,w3],[w68,w2,w5,w358,w1,w4,w3],[w103,w2,w5,w0,w1,w4,w54],[w5,w0,w1,w43,w4,w99,w3],[w168,w2,w0,w1,w43,w4,w3],[w2,w5,w0,w1,w4,w359,w3],[w5,w0,w1,w43,w99,w3],[w168,w2,w0,w1,w43,w3],[w2,w5,w522,w0,w1,w43,w3],[w2,w5,w0,w1,w43,w359,w3],[w523,w2,w5,w0,w1,w43,w3],[w243,w2,w5,w0,w1,w43,w3],[w524,w2,w5,w0,w1,w4,w3],[w525,w103,w2,w0,w1,w4,w3],[w2,w5,w236,w0,w1,w4,w3],[w5,w0,w106,w1,w202,w4,w3],[w341,w2,w0,w106,w1,w4,w3],[w2,w5,w0,w1,w215,w4,w3],[w140,w2,w5,w63,w1,w4,w3],[w2,w5,w315,w0,w1,w4,w3],[w90,w2,w5,w84,w1,w4,w3],[w339,w2,w5,w0,w1,w4,w3],[w47,w85,w5,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_17 : LevelN true s30_T 6 s30_d_6_17 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 353 [14186233745315135740,15523333441654844921,8565648776507514353,607405643241319934,17475900700074640351,16107209779920713837,6770747383617551780,16099079413474647981,5226110069585131398,2913258891640991220,18349036970647914207,13289546669640109405,16071462457416642033,15595397499612515462,16098237803407558321,7926202161912094342,7728486395539676937,17480404199415684017,15264883725314348909,16074073705824873971,17925134784529371910,3310193157938825549,16078177696922880924,7661431363187283925,16130818489565820409,5291166349660765890,8133284852243799296,6444077679503293943,9358207005829705202,14407229572307158199,17530663911960735867,9397308376608693549,2368638317773058528,2158350671191781147,16103022820275118232,10812562885233871200,9358363537307211231,4548075517012471963,5230614256054099727,7926123141002031104,1576014626934423977,14114012499816805371,659563975736684723,3310768687149717215,15667443426615484541,17357419494454981088,4463315651869534573,291773961704767543,2238173425456045824,17298509647825465870,12024345057148919777,15666073286714978305,4440670142731791865,3251587794391508703,10046202368143343865,12024337167470482143,4129228816267653556,80736637200095]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_18 : List (List Nat) := [[w2,w5,w0,w1,w526,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_18 : LevelN true s30_T 6 s30_d_6_18 := levelStep_fast (nl := 1453) (nx := s30_x_5) (decHints s30_P 1 [2]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := ((((s30_d_6_0 ++ s30_d_6_1) ++ (s30_d_6_2 ++ s30_d_6_3)) ++ ((s30_d_6_4 ++ s30_d_6_5) ++ (s30_d_6_6 ++ (s30_d_6_7 ++ s30_d_6_8)))) ++ (((s30_d_6_9 ++ s30_d_6_10) ++ (s30_d_6_11 ++ (s30_d_6_12 ++ s30_d_6_13))) ++ ((s30_d_6_14 ++ s30_d_6_15) ++ (s30_d_6_16 ++ (s30_d_6_17 ++ s30_d_6_18)))))
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s30_l_6_0 s30_l_6_1) (LevelN_append s30_l_6_2 s30_l_6_3)) (LevelN_append (LevelN_append s30_l_6_4 s30_l_6_5) (LevelN_append s30_l_6_6 (LevelN_append s30_l_6_7 s30_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s30_l_6_9 s30_l_6_10) (LevelN_append s30_l_6_11 (LevelN_append s30_l_6_12 s30_l_6_13))) (LevelN_append (LevelN_append s30_l_6_14 s30_l_6_15) (LevelN_append s30_l_6_16 (LevelN_append s30_l_6_17 s30_l_6_18)))))
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 1153 = s30_d_6.length := by decide +kernel
def s30_d_7_0 : List (List Nat) := [[w0,w11,w1,w4,w3,w9],[w22,w0,w1,w4,w3,w9],[w13,w0,w1,w4,w3,w9],[w5,w8,w0,w1,w4,w3,w9],[w28,w5,w0,w1,w4,w3,w9],[w5,w26,w0,w1,w4,w3,w9],[w5,w0,w1,w4,w42,w3,w9],[w55,w5,w0,w1,w4,w3,w9],[w20,w5,w0,w1,w4,w3,w9],[w29,w5,w0,w1,w4,w9],[w5,w0,w6,w1,w4,w3,w9],[w5,w0,w6,w1,w3,w9],[w10,w5,w0,w1,w4,w3,w9],[w10,w5,w0,w1,w3,w9],[w5,w0,w1,w4,w9,w54],[w2,w8,w0,w11,w1,w4,w3],[w2,w0,w11,w1,w69,w4,w3],[w40,w2,w0,w11,w1,w4,w3],[w28,w2,w0,w11,w1,w4,w3],[w2,w26,w0,w11,w1,w4,w3],[w2,w0,w11,w1,w4,w42,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 1153) (nx := s30_x_6) (decHints s30_P 1060 [2266427781948832426,6583751512637256441,17056337127590820988,6583332352931132144,4824503023396682876,14148996500412516671,12275542082874922423,4668907532917686346,4521584086766912,2188484664003367665,76580276496192815,6565773337934778453,14637821101400021777,12818839566866400302,17527803337720511669,6147165406796426179,12990338728157039707,5023014778488288506,11942643193602202572,4769112215509070878,13280851551473431569,1287169018059750074,6582873841963326327,8006862205981159425,2734998073629604088,13453201034730056884,1291672218250649082,1245262180939160439,2157524392481862644,14670190712503591234,10589587558391064010,17296161651153452892,13094054758499303420,4587949220743721393,7905781552204138205,2664665094700462095,13455835170581687211,1129098449174797820,12385494887844234741,5832899404380176799,18065362485400745503,6564870961377697616,12299590869089057551,18067437853763238586,1953255426823026608,12336757474856218459,13141341414354034462,11589485196688181754,12752710679305780410,17798504177999020895,13094058414888127593,16073079946791465393,912887098552345840,6704903267614850671,14373050598828234077,4746632323706916886,17600312583635990208,6799924529685272845,1255411747879015727,13722305637369782751,13092404880336614837,6061265102208730613,16087999117840684465,17628395865782989888,4557717864866079773,4746640204340610804,6869667488757396984,16100370504047757814,17705744817618622785,1226586245578863645,1654765205446571,675329130002125812,13398491470227374081,1157300938861968543,1232932825068117822,72090710906379679,11839036169698414608,1924534436875598522,13218370922200348416,4900220147378270645,18066957845164372996,55202057984406006,5139134115783512065,17368970582462278464,351743793928717341,72339073380946932,6061267721693233409,6133340846332838881,7950330185341884991,13375490724724142816,121328161224241429,6562126700625288094,16107064696615515360,184892926015876433,17893557249759180846,9224876720159454493,15087586437596727296,12629815137459903998,576465193467394036,4937666977398271744,474725758979211631,17775476837957639670,6054253723260077597,2163750316682551306,16138119231599402811,17330660881641787505,5827419452375058580,12089853827524112129,6883917370292277248,6462515886194668474,4902176991979894799,17307259318956490684,12090712673386216599,15987084363772687352,9993309146891284488,1083148663581592709,14566925961547281607,10127602762970528935,4313106505060906111,13515224362757631148,13156871351459100659,16085564971936341859,13080924967145244545,93855219]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w55,w2,w0,w11,w1,w4,w3],[w20,w2,w0,w11,w1,w4,w3],[w2,w0,w11,w1,w4,w3,w27],[w29,w2,w0,w11,w1,w4,w3],[w2,w0,w14,w1,w4,w3],[w2,w0,w17,w1,w4,w3],[w2,w0,w11,w6,w1,w4,w3],[w2,w0,w11,w6,w1,w3],[w2,w0,w11,w1,w4,w141,w3],[w10,w2,w0,w11,w1,w4,w3],[w10,w2,w0,w11,w1,w3],[w75,w2,w0,w11,w1,w4,w3],[w2,w0,w11,w1,w4,w3,w54],[w93,w2,w0,w11,w1,w4,w3],[w2,w0,w11,w1,w4,w3,w74],[w47,w2,w0,w11,w1,w4,w3],[w2,w0,w138,w1,w4,w3],[w2,w240,w0,w1,w4,w3],[w22,w2,w8,w0,w1,w4,w3],[w28,w22,w2,w0,w1,w4,w3],[w22,w2,w26,w0,w1,w4,w3],[w22,w2,w0,w1,w4,w42,w3],[w55,w22,w2,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 1153) (nx := s30_x_6) (decHints s30_P 1069 [17296158260508395466,17693378357322360861,9827382004487872306,4268564377419397918,14103722057829035835,46717591320370616,17709841138762809823,13275360172623060866,17478997565828046323,6421557551063346682,8983714645685624661,2158725627526862794,2258308343203831657,2159917886887859863,16713028575860487593,16548613893174091579,16797855119856042114,4908464201423445848,11664288948181489029,17337997467127374064,706784340572172444,11308711221566414064,680878276160194623,2159615683712200592,18207833519722454951,5733609443186448669,2158528101542131302,11664175829023317850,2158537167136218952,1054369099076984762,5647237181945410239,5022040645523714527,18108913608380971855,5749121244431339464,10321063920194799867,18108959793230956796,16110716967627545800,10948938849469722977,12621652363342461772,17708331716002575823,12817098433108238187,16094851764097588728,18280637952111279025,873127402995968797,6655242856468438876,13969968260653899579,8943575747566282181,18320377473042932730,11238946035773357827,14708188768159580639,18113401803561957983,16130800893583024090,11664089262875960481,2161078967781235707,16091363733035428843,12389633334833970881,12957383047507005919,7862717323294875123,4543638404483399428,4603787664267558670,352389164525628942,15122978825787531008,16131082412001043706,12102719212781171297,13750016514201737204,12686255182890005474,16086046378570760418,16276005883431941329,289406982243098096,4475997521826810378,16275729093913950976,148370313919357028,16107823892034245135,12949650183138031073,2158632542283898359,3407551393492712318,12948554673426140660,17561707250296888819,15122941569134181259,17560725719504253875,4252441076197264925,8897770398435369439,16086046411700796219,17312889070842397905,8865248223610030605,11591994133304963808,5580486605638991940,16879379682005471,721706546357369723,461056565334372512,314633773516585103,5472024112567156805,265712966169648896,10511213556917445621,1089290635898194010,17297867730617048560,3395134508864838685,2158725077699790342,26773040744232255,9978932261545701435,12390902749744896756,12817045318215418804,5788333674736776259,16105919369710127646,8794957917638621169,8794953600464969531,13528641439975706427,6125933608113741299,10343216368973899067,10228202270039727091,12389736165324812767,16081883357850492672,16090268490402035121,16099557164633486785,18031854686525665,18356390803550529120,40565669806153773,2179759675471163536,16163469583800340448,206987489465860241,9079789494214375606,14988145506302648804,16104922778992189454,17462973774660937986,206985275292486651,10313847126957940509,2450290245554348309,2495005642076872751,3312600596596336015,13979176473178740001,441934551792419083,206891190115832543,6930467046669709552,11100802638356831482,16087189862150561163,8155445061155140882,17659422879307083253,14668201970659987757,434237783133452488,1004952927616082059,17923676605571588010,15072977014533098252,16108066064525109426,11989654232043511314,16078566780542957007,6390646213901336338,12956818595248210655,3312600641928377592,9561182276370]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_2 : List (List Nat) := [[w20,w22,w2,w0,w1,w4,w3],[w22,w2,w0,w1,w4,w3,w27],[w29,w22,w2,w0,w1,w4,w3],[w22,w2,w0,w6,w1,w4,w3],[w22,w2,w0,w6,w1,w3],[w10,w22,w2,w0,w1,w4,w3],[w10,w22,w2,w0,w1,w3],[w22,w2,w0,w1,w4,w3,w74],[w47,w22,w2,w0,w1,w4,w3],[w2,w0,w38,w1,w4,w3],[w2,w21,w0,w1,w4,w3],[w13,w2,w8,w0,w1,w4,w3],[w13,w2,w0,w1,w69,w4,w3],[w40,w13,w2,w0,w1,w4,w3],[w28,w13,w2,w0,w1,w4,w3],[w13,w2,w26,w0,w1,w4,w3],[w20,w13,w2,w0,w1,w4,w3],[w13,w2,w0,w1,w4,w3,w27],[w29,w13,w2,w0,w1,w4,w3],[w13,w2,w0,w6,w1,w4,w3],[w13,w2,w0,w6,w1,w3],[w10,w13,w2,w0,w1,w3],[w75,w13,w2,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_2 : LevelN true s30_T 7 s30_d_7_2 := levelStep_fast (nl := 1153) (nx := s30_x_6) (decHints s30_P 1076 [14962647027504146093,2454793818436426997,3311637012547904223,13462106869386633042,1008541816036449725,10021122667065827274,6156971005546275551,16091736427935844127,6166041371483418016,10061655035207815445,317823591367713503,2455968203653648128,18096272043160972785,1504472059873694253,1249065197752374005,13844224230987424432,3313561767181684173,3314577862556256978,206902997134008290,17447753153198087983,1167240797302256173,16108006035889926879,15852718371102597682,14405766452617696,17596371885199728160,17470357914938987309,2534948376242422061,440826172627874066,3312602037885581721,1522824404187188115,1648453231862853713,2892119701161324016,3315178337440292747,16108165502248018043,6773942851540560946,72090742060753019,11592056405297848832,11592095310654862679,3310604932482097255,1518027753248230355,6919370839954903570,16137292428995436826,10039950877305730594,5842668531984969541,13617847046367040907,18180958012573547599,5745744644021178300,18180789785145949436,4818592313949727932,6065772841187683826,16101545118863344351,14574457171643910210,15289153674143870458,13858385243209089759,1526151592302972056,5971550102513406687,14290730124536568276,15765633703825714682,17364206640619138553,18018322640945609229,17364206641918898912,16091256873444964877,3313614546608716370,461307997320306645,18398012932624543888,7124413230783661613,7124484552494820850,3311383973600616260,7124578259708338038,339509331281186570,4680380631049069279,16138136887269155551,17083329859073958002,8277559627720351725,18215383797512744433,3402238552328691524,16092895146441911792,3312523830033774194,51560452545765271,3314472428729758431,4818579119961989095,17300285524321244914,8277339081294223405,17474774961534992395,1004414043801453356,720758871702036245,3311991819882858287,1517136118033696104,16068975609153339872,13575744837494110338,14746479724927288031,3312167964994702028,18267408626993804216,16121967767094421549,3310621673789588066,17883218253089468471,10840435421974926047,8139766903476188943,14748385207696678670,320563934355389503,3311608707390451184,2967295131294818105,7610442796741530335,17297062689002802378,8731904850102544685,3312189579407692511,4446287444952603524,3689172532235992655,2265866153152320223,8211876273364282871,14746105553278263125,3311647286109756618,3311791892535107513,17580133133128167657,11736216332995365165,7930804797247054064,42553253296917670,11736155543347307231,18307031527586344435,17679740109540483040,11736193339059688788,15880452404577709556,7124460602907465366,11736324142332784119,3678537822760480246,16088878747973057167,17724904655322740898,10583234107460322015,13415654442444981049,6819258913959748319,3099596043822575157,1020985804177190955,3102361945262067420,5360092273913803440,10307207972702661419,3317622031256333818,1958490419398900367,17632400936375857887,16111678175975759644,3767874596772990850,3312031248354767923,3473124155194209403,13236215073084791934,17442160081466895863,17323955717257278496,1103218141382601485,3310162712163954911,307831231581385737,17338869998740375044,15866238297529424685,10304386538957393989,589391296999907080,209664]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_3 : List (List Nat) := [[w13,w2,w0,w1,w4,w3,w54],[w93,w13,w2,w0,w1,w4,w3],[w47,w13,w2,w0,w1,w4,w3],[w5,w8,w0,w30,w1,w4,w3],[w5,w0,w30,w1,w4,w3],[w2,w8,w0,w59,w1,w4,w3],[w28,w2,w5,w8,w0,w1,w4,w3],[w28,w2,w5,w8,w0,w4,w3],[w2,w5,w53,w0,w1,w4,w3],[w2,w5,w8,w0,w1,w4,w139,w3],[w88,w2,w5,w8,w0,w1,w4,w3],[w88,w2,w5,w0,w1,w4,w3],[w2,w5,w8,w0,w1,w4,w3,w18],[w2,w5,w8,w0,w1,w4,w18],[w2,w5,w0,w1,w4,w3,w18],[w2,w5,w0,w1,w4,w18],[w345,w2,w5,w0,w1,w4,w3],[w71,w2,w5,w8,w0,w1,w4],[w2,w5,w8,w0,w69,w4,w3],[w2,w5,w8,w0,w1,w4,w42,w3],[w20,w2,w5,w8,w0,w1,w4,w3],[w2,w5,w8,w0,w1,w4,w3,w27],[w2,w5,w8,w0,w6,w1,w4,w3],[w2,w5,w8,w0,w6,w1,w3],[w2,w5,w8,w0,w6,w4,w3],[w2,w5,w8,w0,w6,w3],[w10,w2,w5,w8,w0,w1,w4,w3],[w10,w2,w5,w8,w0,w1,w3],[w75,w2,w5,w8,w0,w4,w3],[w2,w5,w8,w0,w1,w4,w3,w74],[w47,w2,w5,w8,w0,w1,w4,w3],[w2,w5,w26,w0,w1,w69,w4,w3],[w2,w5,w0,w1,w69,w4,w42,w3],[w55,w2,w5,w0,w1,w69,w4,w3],[w20,w2,w5,w0,w1,w69,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_3 : LevelN true s30_T 7 s30_d_7_3 := levelStep_fast (nl := 1153) (nx := s30_x_6) (decHints s30_P 1141 [16072659878958027487,10331363535735839842,744593625328049933,16072417842595815178,18099387370350579122,877627687346132224,17609165815420825072,16089517448759649964,5783534116214754946,16089900512601199327,7608362101595069794,3183469423275855050,982593118282486495,17965667412540665328,5849988888079183634,15343857617640546133,5730985898424413688,16147425554943979005,9782627110490177713,14042113884414329567,17372636162851543178,14042184253236764534,2102601389543534078,1985329929367049456,17334405474578395166,17304850659170668500,7795150447703691476,3310494468740558328,17417058991797377101,17929638291210988845,18073753514673216813,14042091356889922861,12745016488860973061,17928036237970054663,18243517847194361133,4935954022288716936,16348045886254667567,6786349468762385906,13865507874148901599,9092189686617661195,6128829420730380833,16099508990184710879,2200202889827749090,1263297315867021535,5700162400732846859,16107240106173788664,5129023079325627216,9771419177327655048,9833478867941974751,12325780171528142623,17550194299721536223,16077619707626101517,7850879169342599922,15937669194394119666,17500793735847129311,16071969498171649525,3645215241230982320,16102776258460581155,12745001092009294066,16125998269680528121,17907845798818610178,17409840819642281773,1507911961050484582,11597278311681693464,17500858476189724152,9582866126395973885,2292382736855893023,17905799711938784756,1262997252272033581,4467556398979215752,17370700688153370368,278971436416045532,5715594709352624563,7595624517941982225,2819571200823648017,4464478862307712535,1413899331601035616,3321433377249824536,9240816953202776591,440776753775878385,206955662562312692,8277407157464604494,16347804431536103240,16107691275855323015,13852493085256055555,17311271835263632351,4463367663434939889,1431934940854083361,7534716451083223221,1431919837836842086,3311290627255234950,17876389021404684695,3312473485403208749,12046552933350065422,6858410620354041873,1734975958931308817,8277336978748346497,17449223768335614507,3255524372489675069,4464068682019568399,18236164855021428673,7853736652655705901,16084847606793842162,13029722899155569155,8359770898620419573,4463187274794000145,17306755913121706002,16083464775332797680,2891942019246979826,17294458352877904863,2584817730085444653,12890110274597691397,7079078082318900738,17446965705959418912,1340099268373110769,16077319622224704223,1268030350034860067,2387218018852938719,13905747718359139039,16123159824848437488,2584833279613125602,8277605063083305996,5434986251758203438,17794530489092207327,16128021346966830893,4464394134869638691,4463666598038686673,4463687213836918531,17364804823843471667,1084258154755919808,17369275184200236540,352089100989296888,14033293533327141932,4635116554309872642,3737815333490270736,18226875936964293815,16090096196752441405,18101056843286444339,1230802266291798845,2176329143321113567,9501203176445916127,8865567722444964831,17500763288939716352,4890700554166091259,4890765104074584833,12424635463515635,5032040289325791,2326938103935020528,17370451868767149854,1865298533375143997,2478173818575594017,16347786279722626092,3684516438535798534,17706696740466459615,4068162098688260621,3737851617437040115,3313035103131942386,6610490374248855711,17524596272992833839,4466519557396545558,17397136596717269972,3604273832140137533,15591988598540343026,17444394301317397757,4466125741947168061,821]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_4 : List (List Nat) := [[w2,w5,w0,w1,w58,w4,w3],[w2,w5,w0,w1,w58,w3],[w230,w2,w5,w0,w1,w3],[w2,w5,w0,w1,w342,w3],[w2,w5,w0,w1,w92,w4,w3],[w2,w5,w0,w1,w92,w3],[w40,w28,w2,w5,w0,w4,w3],[w40,w2,w5,w0,w1,w4,w42,w3],[w40,w20,w2,w5,w0,w1,w4,w3],[w40,w2,w5,w0,w6,w4,w3],[w40,w2,w5,w0,w6,w3],[w87,w28,w2,w0,w1,w4,w3],[w34,w28,w2,w5,w0,w1,w4,w3],[w34,w2,w5,w0,w1,w4,w3],[w28,w2,w5,w0,w1,w4,w242,w3],[w197,w28,w2,w5,w0,w1,w4,w3],[w28,w2,w5,w0,w82,w1,w4,w3],[w2,w5,w0,w82,w1,w4,w3],[w28,w2,w5,w0,w1,w4,w3,w83],[w2,w5,w0,w1,w4,w3,w83],[w114,w28,w2,w5,w0,w1,w4,w3],[w114,w2,w5,w0,w1,w4,w3],[w28,w2,w5,w26,w0,w1,w4,w3],[w28,w2,w5,w0,w1,w4,w42,w3],[w55,w28,w2,w5,w0,w1,w4,w3],[w28,w20,w2,w5,w0,w1,w4,w3],[w28,w2,w5,w0,w1,w4,w3,w27],[w29,w28,w2,w5,w0,w1,w4,w3],[w28,w2,w5,w0,w6,w1,w4,w3],[w28,w2,w5,w0,w6,w1,w3],[w10,w28,w2,w5,w0,w1,w4,w3],[w10,w28,w2,w5,w0,w1,w3],[w28,w2,w5,w0,w1,w4,w3,w74],[w47,w28,w2,w5,w0,w1,w4,w3],[w2,w26,w0,w124,w1,w4,w3],[w2,w5,w26,w0,w1,w198,w4,w3],[w39,w2,w5,w26,w0,w1,w4,w3],[w39,w2,w5,w0,w1,w4,w3],[w20,w2,w5,w26,w0,w1,w4,w3],[w20,w2,w5,w26,w0,w1,w3],[w2,w5,w26,w0,w1,w4,w3,w89]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_4 : LevelN true s30_T 7 s30_d_7_4 := levelStep_fast (nl := 1153) (nx := s30_x_6) (decHints s30_P 905 [7705678616654977803,451835466917909024,3032012358290693950,4890861083097761011,1692829353069854207,89511114345406833,3315742240510435118,16334905433544545247,1530650288473783793,16365544355845854175,1153451872970030635,2441019305202741984,16365559740419399966,2306096025516904449,16221457755071046462,800245583186113057,10529686537234407451,10321694565319743120,10754024405578821110,2168220952203443704,2158033547432961504,13059861539373187079,4465483123926114784,6043586477322002853,4463105173045198332,141087125870158549,16084829886210764808,5827386681526712659,1431899919354314225,5827387798184639196,13988785440076152305,16078452317915176738,4463076778456253539,17979178438395945046,449784636095030845,16246240815953993547,2173096630208470562,17501008907764365280,17632121020740919383,16086326134287611453,9204231777094278499,16072893932725804536,12550951619544346816,8349400197027323885,8349452973396934129,784434527982477124,4464602008364340191,8349598944354759527,17541268158606163448,8349593710929901117,863862216263069884,10839728756513533707,1004447710788416479,4465085994142785499,9502375577487925016,11961511542296952308,16084308182556930927,16108529603381623682,7497922199921293187,3174461280709800927,4465745499513674688,4463937210566107048,3311033298112798648,12735256422664888270,13897846894906880432,14428959903137622002,16093628621129834390,3619912096265662994,15581891021473983986,4465179251406963679,8112073611108941255,3980606103635465183,2385711576657772017,17415615131485654801,10850470587659261047,8148581687157669366,10655359981599139617,17379553548942171926,8349472034108422461,10426309984785087988,5205582384781662566,17370728176104496947,5493862142878749850,13888037812701099791,158468042105534712,850129055436234684,2535477628621803485,16081158998160813531,1330630337585174899,13552045127844498935,18242679259130819856,17407502398392551475,16138699776651737405,16077168834145810547,2317952428439113363,11024564770750583538,9151596621616517826,17484063515944546314,10655254081805695549,15237944676882571054,12707537440447859663,16069569007262907895,17539899816547315858,17916408966517065789,4464721096261737021,16224748580555436135,3310744784363065857,17843507263182086814,11808213554265811261,16130273170671254539,4463229820641080451,1366028014822088698,1006958635815538168,17882454883262040140,6666651121103682365,14343783659918833800,16103533022382354676,8650837121139737267,8139345742905521119,9637948648108297458,12803939022327725560,13492211197206720689,18287778849429272934,16101143682390572530,16102635826118000051,16653739129971734400,17587365081299402975,18103899312497843213,17421013027271586783,16085800098581130301,12481461712920114371,17524395852528934875,17523703197894432013,9710006898098691980,17884727803183685406,6650477409044765501,1928]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_5 : List (List Nat) := [[w2,w5,w0,w1,w4,w3,w89],[w140,w2,w5,w0,w1,w4,w3],[w2,w5,w26,w0,w1,w42,w3],[w2,w5,w26,w0,w1,w4,w3,w27],[w2,w5,w26,w0,w6,w1,w4,w3],[w2,w5,w26,w0,w6,w1,w3],[w10,w2,w5,w26,w0,w1,w3],[w75,w2,w5,w26,w0,w1,w4,w3],[w2,w5,w26,w0,w1,w4,w3,w54],[w93,w2,w5,w26,w0,w1,w4,w3],[w47,w2,w5,w26,w0,w1,w4,w3],[w2,w5,w0,w1,w4,w42,w3,w27],[w29,w2,w5,w0,w1,w4,w42,w3],[w2,w5,w0,w6,w1,w42,w3],[w2,w5,w0,w15,w1,w4,w3],[w2,w5,w0,w15,w4,w3],[w343,w2,w5,w0,w4,w3],[w2,w5,w0,w1,w4,w42,w3,w54],[w93,w2,w5,w0,w1,w4,w42,w3],[w104,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w121,w1,w4,w3],[w2,w5,w0,w1,w4,w3,w133],[w55,w20,w2,w5,w0,w1,w3],[w55,w2,w5,w0,w1,w4,w3,w27],[w55,w2,w5,w0,w6,w1,w3],[w55,w2,w5,w0,w1,w4,w3,w54],[w93,w55,w2,w5,w0,w1,w4,w3],[w80,w20,w2,w0,w1,w4,w3],[w34,w20,w2,w5,w0,w1,w4,w3],[w20,w2,w5,w0,w1,w136,w4,w3],[w199,w20,w2,w5,w0,w1,w4,w3],[w20,w2,w5,w41,w0,w1,w4,w3],[w2,w5,w41,w0,w1,w4,w3],[w20,w2,w5,w0,w1,w4,w3,w70],[w2,w5,w0,w1,w4,w3,w70],[w90,w20,w2,w5,w0,w1,w4,w3],[w90,w2,w5,w0,w1,w4,w3],[w20,w2,w5,w0,w1,w4,w3,w27],[w29,w20,w2,w5,w0,w1,w4,w3],[w20,w2,w5,w0,w6,w1,w4,w3],[w20,w2,w5,w0,w6,w1,w3],[w10,w20,w2,w5,w0,w1,w3],[w75,w20,w2,w5,w0,w1,w4,w3],[w20,w2,w5,w0,w1,w4,w3,w54],[w93,w20,w2,w5,w0,w1,w4,w3],[w47,w20,w2,w5,w0,w1,w4,w3],[w29,w2,w5,w0,w1,w4,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_5 : LevelN true s30_T 7 s30_d_7_5 := levelStep_fast (nl := 1153) (nx := s30_x_6) (decHints s30_P 1101 [8939072241914572141,17709783963126143755,9698101106610823469,17997474329330661176,12961126372862700605,9731283585391881518,10981579712055324856,15567973884314683529,16094863610526335206,2161661712669734034,17996629433208856450,17550444045424361773,15266976047862123837,17743996850405241650,17802531426446294333,4463908505389293388,16084690997765791516,4467501543993038291,918979940223868781,3099830054099869483,14951174459599158191,15293660419094294004,12961344322322362914,4463282596142248488,16077503084657242412,10158664866856827091,14789253638755928907,17527679758215541555,1007240349724373068,1004438486154457308,18046169070268035239,2485128525151971085,18175958290793931743,16105483655841607921,14114035529797308371,16079837815211276019,16419880732521788611,17402804228675854208,9638792980411312957,6652150368113225927,17807055634122458079,16419969615019462205,5039748759638033270,17934423434819789045,13897921532068428813,16093347141243614719,3675782611383220707,7196700793653867307,17559040111918452208,17542151654925647421,16014223109476479805,5551561675719684275,17644577632253975307,4464921689321138205,1360018015599380222,17578358573842244413,16116199373517349949,3689054079791870419,17572798621918945138,4465166146332474866,4466395329800827762,4465289188416413535,1870353743188217215,17205863700144852557,3310689726197874165,17572788726465290047,16420050703815532346,16389511585996881396,4466713072756456401,8062039538674941407,14407824517267414528,3594187177182769152,16120908427929231134,16079526183704592371,17519601019665461508,8015838680116838205,1115035154393444530,3480704323256545477,16091626248483337015,12436723309344780593,1111894272934862764,12732151905268940277,16116164190973970161,5617843142504977104,9457298492244227648,4463969950695457410,16095950792064967417,17743934315275712260,12957101748330225507,17838679087786275248,9837715994949377912,4580246529260779399,8300820543282630134,3518401682221425523,16090532389664536627,18231942899031030788,16090532404712759097,14081926963651539234,14929436281014530111,4463685376342810420,18376057654428431353,18279966911441632525,16069210670043723021,4463371654284572496,5616574634155264888,17447922443197714225,5618307596036292941,3964538845597589329,8371623095955053263,16117663221163770591,10164053166442345105,16085515949619859679,5618826435546183700,1503935579392565169,10164049997525503484,16085661935117714399,6702004901306564116,16134213770969853403,5618263484076704292,10470289196827533106,18076813046690555103,15829586692234232397,11623210324776527071,12776142049818856946,8952582272503528946,12803935109606071213,5617850968186483120,16725795730276456066,17591868938625056991,4463686421443483661,2611510029787856136,5618844027336056610,4465727907754276786,2657055945385107324,17459877703718161917,17799155848909741837,8786744771942931305,16046073731856665612,10922037294633185488,3809870689493149965,3809820219668656322,16079597652162072052,8678655511837289252,5618298669409558284,865621302757494163,3809929187680787211,12920249144641016058,1012187649640510687,16072610594608438367,2260302198914021522,15050872464515223031,17715944122387484154,16080140940270792672,15975920671344360740,1318984675103673850,17307545869531235551,851425571146546189,17523553617562170032,3454815214792597458,16101017320155139581,16083284395549391908,11510090081840864564,13622813355226697208,18145248314415370463,6074784444642259501,4962741553727476703,9454045513112636918,16072273684487474675,8897970805970832496,1316140855529960240,16138352273296471263,1007804521199303888,18242306238138474439,16110587482292083629,10331016611087977408,16078594274434960893,18177899933780802372,1478270561244140621,17836238786210243807,5616322296531616589,13218372174831007603,16092914257636888048,382233649218541858,87263]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_6 : List (List Nat) := [[w2,w5,w0,w6,w1,w4,w3,w27],[w2,w5,w0,w6,w1,w3,w27],[w10,w2,w5,w0,w1,w4,w3,w27],[w10,w2,w5,w0,w1,w3,w27],[w2,w5,w0,w1,w4,w27,w54],[w2,w5,w0,w78,w1,w4,w3,w27],[w2,w5,w0,w78,w1,w4,w3],[w114,w2,w5,w0,w1,w4,w3,w27],[w2,w5,w0,w1,w101,w4,w3,w27],[w2,w5,w0,w1,w101,w4,w3],[w2,w5,w0,w1,w4,w3,w27,w353],[w90,w2,w5,w0,w1,w4,w3,w27],[w354,w2,w5,w0,w1,w4,w3,w27],[w29,w2,w120,w0,w1,w4,w3],[w29,w2,w5,w0,w122,w1,w4,w3],[w2,w5,w0,w122,w1,w4,w3],[w29,w2,w5,w0,w1,w4,w200,w3],[w29,w2,w5,w0,w1,w102,w4,w3],[w2,w5,w0,w1,w102,w4,w3],[w29,w2,w5,w0,w6,w1,w4,w3],[w29,w2,w5,w0,w6,w1,w3],[w29,w10,w2,w5,w0,w1,w4,w3],[w29,w10,w2,w5,w0,w1,w3],[w5,w0,w6,w1,w12,w4,w3],[w5,w0,w1,w12,w4,w3],[w24,w2,w0,w6,w1,w4,w3],[w2,w5,w53,w0,w6,w1,w4,w3],[w2,w5,w0,w6,w1,w16,w4,w3],[w2,w5,w0,w1,w16,w4,w3],[w23,w2,w5,w0,w6,w1,w4,w3],[w23,w2,w5,w0,w1,w4,w3],[w34,w2,w5,w0,w6,w1,w4,w3],[w2,w5,w0,w6,w1,w4,w3,w7],[w2,w5,w0,w6,w1,w4,w7],[w2,w5,w0,w1,w4,w3,w7],[w2,w5,w0,w1,w4,w7],[w67,w2,w5,w0,w6,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_6 : LevelN true s30_T 7 s30_d_7_6 := levelStep_fast (nl := 1153) (nx := s30_x_6) (decHints s30_P 1141 [8211712547606385887,6115733627360325108,7299759418262244852,10758521739210609887,17501451381160234483,5617199843363577101,1229522140034765237,16075410711962997983,16133386990570642516,1607205697463648084,382226667988477151,16088632426592425759,8524737290402231652,8452689783386198239,7268596720403506399,6115807265022074697,17570316702781333271,1157685748382688845,16073699188974129631,1248868265396932948,16091737128411968945,17748109856502537618,1442241572945753873,15050848566626032143,16075121623669399327,5616464521404030820,2157525147069389591,3355990142989276345,11042246949244704551,16101060119789653489,9605599048321929235,16079420631893042399,3594117803589701856,800246292242724063,3311770591692680475,3981062083644582306,4993921567304859127,7268692485609049586,15480990502299586040,8421463511790390774,17349805162271923989,5617080409485795152,1006226252206759875,9646955985495782222,9760671777806701915,1005861226846647519,12055557747200882014,17678983758835744271,1474733153970014029,1948898610718306690,7595682852320123659,2822118642788758751,17527856776279562279,9749714718894262349,18306939254129572012,16209992144001013581,10511133301438880523,10849410861633687774,3979543733142572534,2487358289132619831,13891221419774411999,9621060445541239920,9574428422558414047,5624811626187738611,9821778458440934111,307006492713681168,5618949580965933328,382226672206012344,13767972388699917809,16073711085345961024,17892222462338338900,14114008224740204337,10727396257150399295,9821776442243972993,76617908157500915,1229487404295343600,17602686316394180898,1263345416932383053,17370750308452670961,11243736480680580429,14453422816231014414,11243681632835743225,17344170762088071182,16125505683706587469,4464302943050268052,4962949532064407405,10727310432558830290,1895435609115807230,16081513851061970143,1108149778978624676,16075217200652087302,13970056099555833764,2512727158982220807,3312890779772641725,16068863527704182906,3255325441919138707,7515929799485764831,16081516507530650033,11880352996472719780,3110610362562318778,7124461033044616415,2234544834123017719,16509924194460978677,2261965851471453952,18036352066772422133,17682222587342533855,16069210681099910461,17416791125048996676,16090039802818145101,13033288707554100660,17993251879560018103,12199671652873972557,15730496602139442975,14114278050379620575,13033167409805995505,14186333663644671885,16126717297115614704,5616748359574032036,15267170017715937243,14186088472443637241,1948689962434949682,16126551300692187915,2512743393614756033,14800170739271585182,17448035475439264479,17815677006069589565,17371755185520038879,16078734261488915021,7295257197314111075,6146840796416832290,3612736755649135839,13970023167663857443,12889251554470646267,15267187609773072259,11262931767567601146,7534717553323197663,9455346047548758118,1006626944766637858,15129997712458325886,16107584624451855071,9083180202074868883,17882387691605902559,17432393957607723597,8001574870905117005,8957096107042352627,17425798106439468255,4746543954754926925,12707801300277785611,17383135860288184082,13921244467502730573,1016705916196179441,2157724314065703361,13033394510748773356,16951604934728175089,13164830582766482446,2039566259065802238,17308424067647849695,16122391867833677373,8206046409561862676,1861358542633434033,2158034893600904415,13640824587563045284,1512116498778360603,10850457123949829953,5616926477398134262,2149588685910147448,2221646510745154366,1356954653772878353,1995905095551762716,4738281576649048348,2212652712583094251,18353501000527175489,16492159083893541421,4466888991696895472,2183666672458251101,14187710184812635359,16491924433204351425,13323019331235330838,12559966557672771867,4950827361094201793,13712881617296929503]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_7 : List (List Nat) := [[w67,w2,w5,w0,w1,w4,w3],[w31,w2,w5,w0,w6,w1,w4],[w10,w2,w5,w0,w6,w1,w3],[w10,w2,w5,w0,w6,w3],[w2,w5,w0,w6,w1,w3,w74],[w47,w2,w5,w0,w6,w1,w4,w3],[w47,w2,w5,w0,w6,w1,w3],[w5,w0,w6,w1,w12,w3],[w24,w2,w0,w6,w1,w3],[w2,w5,w53,w0,w6,w1,w3],[w2,w5,w0,w6,w1,w16,w3],[w23,w2,w5,w0,w6,w1,w3],[w34,w2,w5,w0,w6,w1,w3],[w2,w5,w0,w6,w1,w3,w7],[w2,w5,w0,w6,w1,w7],[w67,w2,w5,w0,w6,w1,w3],[w31,w2,w5,w0,w6,w1],[w2,w5,w527,w0,w1,w4,w3],[w239,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w60,w1,w4,w3],[w2,w5,w56,w0,w1,w4,w3],[w2,w5,w0,w1,w4,w3,w95]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_7 : LevelN true s30_T 7 s30_d_7_7 := levelStep_fast (nl := 1153) (nx := s30_x_6) (decHints s30_P 1053 [795748320883826443,9548721780839454313,2022913237172806879,16274370729742090001,3048357896448491974,2158034952786257119,16094543405120771117,3314265455497123508,14186106064754499467,15266940176292466169,8380621752586092028,3602402454244561439,5616833380026101808,16068864443308438287,72658892048168100,556111950183125471,17452256835130559986,9502538373982904188,16077450306321006072,3607996923046205652,3315180536476262350,16203679746209931487,16203826174820503032,112042368464449800,15496306106858041567,15496320554072109279,17367015635990023664,16117342875827506253,1263345420153590228,2009977200424768735,3675237987903333599,216482521721125873,17644841879057675315,5570380113873072947,2815614198280820593,6177712592004636455,4029963001911001391,16135339667103944963,2816707859126810100,16075586634108704551,2157524982198122740,3692372366519649389,16112761357171913521,11243739773805529041,3687867555294868703,11244068660917029312,17645049798907453200,4845298308550184445,17644833126354247424,11911441573344169935,6507126025575302367,16073450359754433759,1098981599558365701,18347660552849914886,63806953370898525,249275705396779,13017142317794929451,17316886276928651490,16163970051269254993,423132889599660530,12708588626641968632,7196471087083168735,9574570679225433594,17616827534374395726,17645206681344262237,1576244407764840541,16136943861750652400,17487743416102157300,17487624747501691229,16106576477765471517,6770092075452856325,18243872487347642161,17378333166403539293,16105257058258870621,18020554750539200900,5422718724956205405,18164670399777136459,355789855048847709,15123031495035258096,15638150535787126265,17487524687114350076,12780646289392787805,17956941340516226527,16120140061040673341,4345393260941996707,18380843186675631327,16100999728029700701,13131918386977960741,18158868144000917266,15127840415989825788,18380843684440956672,17959777128445856516,17644852122558291441,2269266593118555645,16073015003914937597,3557269979056437765,13269257559413298655,4464398962099633652,2729124534501564218,18243996732040044025,247417410719564381,6768957707150815920,6773166730197880578,6769440539485200354,6115628113175371762,15203858630951788031,8013871664797512319,16101263616353787379,6770922204522476565,15339196825306652546,4854303386084326897,1279336338391369183,16073365667112673040,1459467272152436689,4463830523172634688,17435771703515877827,16120720620913652573,10618908552754755637,1279465800836786145,1298689379216202772,13953099363461962780,16999752557308625345,16955214631403437748,16955699329600713745,17376540758877353439,16114510531475247709,17628179477713460531,16132841632283214685,5618756066734898997,1467594054650892638,77482442982022913,17601720563883066368,7232201650295797069,16076752488980499953,6770108578210583301,2009976654526353888,13695939253690916337,4819378560723846623,18236727724008136542,17384842315538834013,12732237232293933885,9696415502415540401,2815156462897279520,12804209494731068210,4479223954375350528,2323327374786130403,11389025256559747890,18010370662051995871,11056582680517402847,17769357910372277750,4890660951363131149,16083267773980491248,15144955594165580644,5618014186675977727,806413573948825446,5899586735299037979,9829538743255436789,2486518759275880671,6770942284045713631,16105773155086792868,3671805001868477540,800245528127205651,7595658395850497819,6771274524812207327,1671734249982603700,53621362]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_8 : List (List Nat) := [[w47,w10,w2,w5,w0,w1,w3],[w10,w2,w113,w0,w1,w3],[w10,w2,w5,w0,w60,w1,w3],[w10,w2,w5,w56,w0,w1,w3],[w10,w2,w5,w0,w1,w3,w95],[w2,w5,w0,w134,w1,w4,w3],[w2,w5,w241,w0,w1,w4,w3],[w2,w5,w49,w0,w1,w4,w3],[w2,w5,w49,w1,w4,w3],[w68,w2,w5,w0,w1,w4,w3],[w68,w2,w5,w1,w4,w3],[w2,w5,w0,w1,w4,w54,w74],[w2,w5,w0,w1,w43,w4,w3],[w2,w5,w0,w1,w43,w3],[w344,w2,w5,w0,w1,w3],[w2,w5,w205,w0,w1,w4,w3],[w103,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w106,w1,w4,w3],[w140,w47,w2,w5,w0,w1,w4,w3],[w47,w2,w5,w0,w63,w1,w4,w3],[w2,w5,w0,w63,w1,w4,w3],[w90,w47,w2,w5,w0,w1,w4,w3],[w47,w2,w5,w84,w0,w1,w4,w3],[w2,w5,w84,w0,w1,w4,w3],[w67,w47,w2,w5,w0,w1,w4,w3],[w47,w2,w5,w0,w91,w1,w4,w3],[w2,w5,w0,w91,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_8 : LevelN true s30_T 7 s30_d_7_8 := levelStep_fast (nl := 1153) (nx := s30_x_6) (decHints s30_P 926 [18429819309476876337,2437676644704437341,5251723906595873554,12690636548165853969,14847788314298186503,16070903816971481824,17851782797534645472,8897784343058059040,16089008371978747380,3328230786658597220,17644891434391651807,877931313789537776,2160004746916527151,12706307643228086174,17974111832368013063,9961385423646470957,2469062595382502623,6187900043283414514,17608498348962296593,3387539108876120883,18077694842917105420,12850422831328059146,1004460475546656519,14930491791930089406,16083864935674540583,16112258736191378324,1383470622063852388,17366162850671694099,14289345490751639069,4129235043053034993,12732575624683935199,17766944750139715761,12889023023215437149,18248007494699708969,17573718913153574111,802328031471545357,7568695448972233499,3712059742721417736,4962828418694099167,12685263019248328985,7566246514187436464,16212428659576342888,9401020322534064673,8149843073436081971,2036998740843135458,37539473921289752,16086296770495127072,12889071252769081685,16107781435689147917,9088564971661499221,17769234567957361121,5616682673891624285,2163717375984087972,16149659709461168129,16419875952334406177,15298152979236933105,16289051320088928737,1611708562008268273,16149382560258090463,18099389522400772115,6142661350054044128,6772201197242006353,1232773655515566390,6769385989468828023,80503701718637382,16098513830958920159,14041955554669127013,4465957707314487169,4962792301769580334,13942667220680648494,2172388883913863441,16081792616590860032,7340636511848629745,7340751247871450632,16293491725743578618,16338550449618415895,3314930930205859379,16293464771070980575,17415615131498454545,10995123522679397901,2486518965433911430,17904180661300585951,12916127985701210685,7340701988334711216,6769520073204012654,16203793957580665846,15560463430391303678,17889387558793507024,3815920027126979133,530846072281720287,4796085189500537627,3679829529425701193,4890814903480704504,16492026200615629593,14064198353366883350,8493731988648563440,4105210615540604803,12416693617887484683,12423577237423979967,16072269746171491039,4463265004107201076,6770334455257423678,3708489441466065479,16099678474647588343,5833698495706298164,13686966282335247864,9698008546078142896,9867138261610567830,4336394209850161039,3995598211505072264,4608394046711134323,6769706689931566982,17171646955750775671,9173255683198738209,5760630662944725771,6771245800003561833,8151204026214381703,18078820094912700946,65113933]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := (((s30_d_7_0 ++ s30_d_7_1) ++ (s30_d_7_2 ++ s30_d_7_3)) ++ ((s30_d_7_4 ++ s30_d_7_5) ++ (s30_d_7_6 ++ (s30_d_7_7 ++ s30_d_7_8))))
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append (LevelN_append (LevelN_append s30_l_7_0 s30_l_7_1) (LevelN_append s30_l_7_2 s30_l_7_3)) (LevelN_append (LevelN_append s30_l_7_4 s30_l_7_5) (LevelN_append s30_l_7_6 (LevelN_append s30_l_7_7 s30_l_7_8))))
def s30_x_7 := toC16 s30_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_7 : 276 = s30_d_7.length := by decide +kernel
def s30_d_8_0 : List (List Nat) := [[w5,w0,w1,w4,w3,w9],[w2,w0,w11,w1,w4,w3],[w22,w2,w0,w1,w4,w3],[w13,w2,w0,w1,w4,w3],[w2,w5,w8,w0,w1,w4,w3],[w2,w5,w0,w1,w69,w4,w3],[w40,w2,w5,w0,w1,w4,w3],[w28,w2,w5,w0,w1,w4,w3],[w2,w5,w26,w0,w1,w4,w3],[w2,w5,w0,w1,w4,w42,w3],[w55,w2,w5,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_0 : LevelN true s30_T 8 s30_d_8_0 := levelStep_fast (nl := 276) (nx := s30_x_7) (decHints s30_P 891 [9292515213551218522,17700731925904598362,9511091702525268369,1953255401048669999,1891393032938405723,6564870961483034487,11592465215646970343,18022965770399506655,18306564029394124301,11686838894048710138,17532272528815284447,4559044971410567152,3343165597444489043,17672112793502770239,6228292422173990756,7387860409382853877,16114414898609822102,16114058278851289328,18050692980039196912,2158173246710943501,8022074081890311954,3398003164068576505,5042746618941712118,11394634128744726117,17356769544825333401,11790970142717960097,18047034148650086623,1377523826194456333,17626902433432730735,8032718826327438681,403621192167628638,16365502371781872430,9273739423463191007,17294421253973471259,657261864902733581,4746625986250076383,5724902408345063520,2733722850870898434,4618994674201228016,4543560687971082768,17672651845203372536,9520037049624781853,12978803084912837087,17447672775010688497,17373936884514316149,11523019981615863831,2157898350808129327,1202325989177237877,1954758097565001184,5629499761626190816,11470112061928122665,4543555753590529538,16076438148915469810,5899481302492388689,2482083754302185007,2459442632403808786,2493061674741961227,16291241632884519135,2459289905736850929,1093813125328821767,86095256623382543,9561003771592630814,9664149202277372799,1963303289954899682,11025638767820271839,2490603134698610735,7052407278533572082,16084517268051946234,17325874922024468065,17501112993548722068,17294420974245003021,229419969022017293,3388165984330445023,17309004771737207536,1171154637999320834,17457673931346802527,11164730787200917335,9162995272600590463,8205296914927132154,67756433414925054,1081136707575746331,3390648613987159936,584894335457034488,13996990307603616966,14177650344377222340,9453933355519492916,16080135396938939039,2159341723597665153,17903739808950378344,3717754423384515869,7893264094036211699,2161076033191379423,17540796820826844648,3509117330388097309,3436522557982946075,16774571109949288702,7175188116840581621,12661058893965593699,3878693946573170164,17532794477127529743,2158166631604504861,1114955312855720809,8494722354975332341,1959263147246089011,3702915690325029299,16082972414724486041,17812649667286940561,16582119822347214433,7059462105876864561,17138692324373420046,9344830610279230706,16797855136762181247,7201787938230985720,8503893712478687]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_1 : List (List Nat) := [[w20,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w1,w4,w3,w27],[w29,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w6,w1,w4,w3],[w2,w5,w0,w6,w1,w3],[w2,w5,w0,w1,w4,w141,w3],[w10,w2,w5,w0,w1,w4,w3],[w10,w2,w5,w0,w1,w3],[w75,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w1,w4,w3,w54]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_1 : LevelN true s30_T 8 s30_d_8_1 := levelStep_fast (nl := 276) (nx := s30_x_7) (decHints s30_P 923 [818840793956289373,7410107723718187995,16098947694549219803,17771730957303227553,8124511002059307549,18059961833753190879,16560645013601303069,12916283990207230704,15795210052872041965,18253616823149639263,9165734948923473719,16072251942039915583,886069754231258785,6625652723463093855,1005909038419615315,13038166503536548687,17820477587442306549,1967806889676197645,14120282044267170651,5901767144275113445,17991617830983390809,16134460067698157597,13776077716985904289,12817116025241411062,18136522878600836889,2417023090432264989,873127405946794471,3178973584644906483,10439074948266719091,2158795472399729073,16106974092760278588,13969968260625603393,2158213146823393157,16534317180322439036,6563354733364245937,8183286105287554481,17677164016622439927,16670622565294007780,8196427830909669761,2159968016097468279,16653398688787198380,1083966796908670469,796787351305974198,598251916015119,4544238633946931443,14825928028967014145,16099745274227706125,13838786508569472961,18262057851526331853,13810834516489551977,5556865597963050490,9161141819754085311,17567129831733665268,18348192617926445341,2459866007153144107,15122943641381887857,17412317838627905016,4454586917160733981,16082655613140521439,86098216027553745,2158929590067007278,17365917572563791918,15856980619329335362,279750788091068636,16073417997677503196,2159161420843709665,17897831735463092094,16076374985439834519,16275759257702235601,2009132171005926904,2355978754668233234,6049143608864541474,2749774281599492096,17446436853715969577,2441476693221887517,2819785311087354418,12905963802217357602,3691143230656821552,6985997686326639807,518812197467927074,3472312751111327534,129743007481909038,1081443494668857871,3328739774322115106,6133323267158520335,1422906849740095266,15122860757759865311,3607967271832641341,4381777252059132721,3607105327447805744,15933160376375701983,1395867340649714143,1153520519145648864,8761939925600831,12029152129569583631,15500811738875367488,2387220896488824305,7073220639210545330,2806269380647855654,6986788562824978210,3467250409039598194,16285025388738969603,2157820218804744195,1494970673338114677,2185111211735245342,10589941234457780704,6132531267042484711,2195679839642342767,17429601696314922389,17833796071491207146,3324376849251268475,16654847151234294671,16081775785152039156,2846259430191673073]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_2 : List (List Nat) := [[w93,w2,w5,w0,w1,w4,w3],[w2,w5,w0,w1,w4,w3,w74],[w47,w2,w5,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_2 : LevelN true s30_T 8 s30_d_8_2 := levelStep_fast (nl := 276) (nx := s30_x_7) (decHints s30_P 254 [7319768871254823088,10011802911915480421,8147877154560374545,72094981745141106,3337552524186304113,2160706452700692335,2382939918947106713,17704183735260770833,6563353177618083597,806622668972826161,16552687848050217395,3916256292725974834,2179304472579481078,4521383334644756967,8607662529583239647,3595881530018246131,17417654924637582567,7306409846484205325,17582861945076375445,16121230758573461549,11887535850372593410,6283058024501158177,9155243787883076382,8642653096588456283,3338398082586858814,16116959270458522015,1017235066838004113,5652333220821328351,30579]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8 : List (List Nat) := (s30_d_8_0 ++ (s30_d_8_1 ++ s30_d_8_2))
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := (LevelN_append s30_l_8_0 (LevelN_append s30_l_8_1 s30_l_8_2))
def s30_x_8 := toC16 s30_d_8
theorem s30_n_8 : 24 = s30_d_8.length := rfl
def s30_d_9 : List (List Nat) := [[w2,w5,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_9 : LevelN true s30_T 9 s30_d_9 := levelStep_fast (nl := 24) (nx := s30_x_8) (decHints s30_P 42 [17983120367987785227,16830500366947051904,17507813795461804785,11815544865621798975,5980515550249325303,17527859412905980479,1987]) s30_cfg s30_l_8 s30_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 10 := lowSearch s30_B s30_l_9 (by decide +kernel)

def T_raw : Nat := 18226068726993978709
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s30_T) (V := 12) (p0 := 0) (p1 := 1) (p2 := 37) (p3 := 45) (by decide +kernel) (by decide +kernel) s30_B (by change LowN true s30_R s30_T 10; exact s30_L) h hlt

end PEqualNP.Outside.V_meta_130053__k12

theorem PEqualNP.Outside.V_meta_130053__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226068726993978709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226068726993978709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130053__k12.upper, PEqualNP.Outside.V_meta_130053__k12.lower⟩
