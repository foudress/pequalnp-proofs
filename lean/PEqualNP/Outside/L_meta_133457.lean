import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133457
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 18446462603027742720
def w2 : Nat := 18374966859414961920
def w3 : Nat := 17361641481138401520
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18446744069414584320
def w6 : Nat := 18229723555195321596
def w7 : Nat := 18374686483949813760
def w8 : Nat := 13889313184910721216
def w9 : Nat := 16927600444109941482
def w10 : Nat := 18446742978492890880
def w11 : Nat := 18229723550950883328
def w12 : Nat := 17216961135462248174
def w13 : Nat := 6124988953138320640
def w14 : Nat := 18158790778715962368
def w15 : Nat := 6076574518398440532
def w16 : Nat := 12153149036796881064
def w17 : Nat := 18085043209519168250
def w18 : Nat := 4919131752989213764
def w19 : Nat := 280375465148160
def w20 : Nat := 18422724877122972330
def w21 : Nat := 868082074056920076
def w22 : Nat := 18229722472863562752
def w23 : Nat := 16782920098433788136
def w24 : Nat := 1080880403494997760
def w25 : Nat := 14699973487531969536
def w26 : Nat := 18229445395933298688
def w27 : Nat := 71209853409623292
def w28 : Nat := 18422818335611355050
def w29 : Nat := 12250071364765024000
def w30 : Nat := 278159262022908
def w31 : Nat := 72056494543077120
def w32 : Nat := 57646071807790284
def w33 : Nat := 4340410370284600380
def w34 : Nat := 16927599439087593984
def w35 : Nat := 17149969068787297792
def w36 : Nat := 18422818331321958400
def w37 : Nat := 1012762419733073422
def w38 : Nat := 216453157629263616
def w39 : Nat := 187647121205930
def w40 : Nat := 16861734294521965056
def w41 : Nat := 18422724872833597440
def w42 : Nat := 17197820544983690922
def w43 : Nat := 48038393173158570
def w44 : Nat := 4244438268
def w45 : Nat := 17294086455919964160
def w46 : Nat := 17216960113260031488
def w47 : Nat := 18206079296368868520
def w48 : Nat := 17940362863843014904
def w49 : Nat := 18432332555757604044
def w50 : Nat := 18374967950353367040
def w51 : Nat := 15914838024376868060
def w52 : Nat := 5787213827046133840
def w53 : Nat := 18422159719556229288
def w54 : Nat := 9838263505978427528
def w55 : Nat := 18205986937392113832
def w56 : Nat := 225176545447116
def w57 : Nat := 18350759642045021866
def w58 : Nat := 12249977906276641280
def w59 : Nat := 18374403900871474942
def w60 : Nat := 18442505391958978800
def w61 : Nat := 17216698429492559872
def w62 : Nat := 67253750442421998
def w63 : Nat := 18446650250148948650
def w64 : Nat := 18084954904991541930
def w65 : Nat := 1081144286285725440
def w66 : Nat := 6124895494649937920
def w67 : Nat := 18158791861047721212
def w68 : Nat := 18374873400926579200
def w69 : Nat := 17072280789786094828
def w70 : Nat := 18428941610357145792
def w71 : Nat := 868294004923223244
def w72 : Nat := 18158513701785698304
def w73 : Nat := 12587190073825341102
def w74 : Nat := 18446650245854003200
def w75 : Nat := 723401728380766730
def w76 : Nat := 14468034567615334600
def w77 : Nat := 18432388630850633676
def w78 : Nat := 17361376567555522560
def w79 : Nat := 14757170082422194176
def w80 : Nat := 18229630835441313960
def w81 : Nat := 258290743306986
def w82 : Nat := 6149102336926023680
def w83 : Nat := 5497853135693827148
def w84 : Nat := 6148820867675914240
def w85 : Nat := 16915778314696714944
def w86 : Nat := 16927342153366634496
def w87 : Nat := 6125175870115086080
def w88 : Nat := 11574427654092267680
def w89 : Nat := 18062524867779689130
def w90 : Nat := 1446803456761533460
def w91 : Nat := 12658122850304700330
def w92 : Nat := 18216198479838769152
def w93 : Nat := 18216212550151634124
def w94 : Nat := 12610271374108307200
def w95 : Nat := 4557430618215890688
def w96 : Nat := 12153241756550888700
def w97 : Nat := 6269106340270987008
def w98 : Nat := 14757448241684217084
def w99 : Nat := 18446687779573189836
def w100 : Nat := 17197745778192984746
def w101 : Nat := 1083689698654292490
def w102 : Nat := 17216886076613765802
def w103 : Nat := 14700029562624999168
def w104 : Nat := 4539697694678990592
def w105 : Nat := 71208771077864448
def w106 : Nat := 4340410112586562560
def w107 : Nat := 18374687574888284160
def w108 : Nat := 12321567108377804800
def w109 : Nat := 14902075604643794638
def w110 : Nat := 18374779942438196480
def w111 : Nat := 18062436906849446570
def w112 : Nat := 66123435308935914
def w113 : Nat := 14450019894223751304
def w114 : Nat := 18369895542419290794
def w115 : Nat := 14738179901698377864
def w116 : Nat := 18014673391583296000
def w117 : Nat := 18226345803934399728
def w118 : Nat := 1013009672410427118
def w119 : Nat := 12317044739742297838
def w120 : Nat := 14770959040569474300
def w121 : Nat := 360568345738673920
def w122 : Nat := 15982393049595305420
def w123 : Nat := 14973571339666640844
def w124 : Nat := 16782919102001375232
def w125 : Nat := 1519144634268254208
def w126 : Nat := 1012762359603531264
def w127 : Nat := 1657349952025663232
def w128 : Nat := 6293594663250515712
def w129 : Nat := 13901181493812325098
def w130 : Nat := 16927554084232937664
def w131 : Nat := 18422537230001766400
def w132 : Nat := 12297829379609722880
def w133 : Nat := 6148914689804861440
def w134 : Nat := 18374689782484697856
def w135 : Nat := 281470681743360
def w136 : Nat := 1084258154755919628
def w137 : Nat := 1084820013787778574
def w138 : Nat := 6072066159946256384
def w139 : Nat := 1011636502646099466
def w140 : Nat := 12176885654600088828
def w141 : Nat := 18378077429350272012
def w142 : Nat := 4551496734348028458
def w143 : Nat := 6072070850050544708
def w144 : Nat := 12587260717447442158
def w145 : Nat := 6144110851919201348
def w146 : Nat := 18441940234392235758
def w147 : Nat := 1084254856221035532
def w148 : Nat := 216176080698999552
def w149 : Nat := 1657605038723366656
def w150 : Nat := 18374402809949781504
def w151 : Nat := 217016837727256490
def w152 : Nat := 12250071366190825468
def w153 : Nat := 12153244694308519848
def w154 : Nat := 18422724877111787520
def w155 : Nat := 16717616907389298688
def w156 : Nat := 18440270050459451368
def w157 : Nat := 18350759637772402688
def w158 : Nat := 16861688115033587712
def w159 : Nat := 258110354680512
def w160 : Nat := 18158698419739207680
def w161 : Nat := 277798484769960
def w162 : Nat := 23922057311223036
def w163 : Nat := 18254773745796643840
def w164 : Nat := 6125174753423588860
def w165 : Nat := 12153148315242375168
def w166 : Nat := 18374403540094221994
def w167 : Nat := 144681067230659242
def w168 : Nat := 6076574157621187584
def w169 : Nat := 1085102528146640640
def w170 : Nat := 18084767257870336000
def w171 : Nat := 17149970090989514478
def w172 : Nat := 18446556061516125440
def w173 : Nat := 18446739679958006784
def w174 : Nat := 6148914326164296960
def w175 : Nat := 12297922840961417130
def w176 : Nat := 6845575888801652480
def w177 : Nat := 1083695196212432650
def w178 : Nat := 66992066674950382
def w179 : Nat := 57421771435671756
def w180 : Nat := 768438411859724970
def w181 : Nat := 18442521884633399280
def w182 : Nat := 71775010976366334
def w183 : Nat := 18228593240061835512
def w184 : Nat := 15402522660059529408
def w185 : Nat := 18440809919258749674
def w186 : Nat := 18350667283068267178
def w187 : Nat := 6142980536785715264
def w188 : Nat := 6148632112453145684
def w189 : Nat := 3617008641903833650
def w190 : Nat := 289581452671372492
def w191 : Nat := 17293822573129236480
def w192 : Nat := 1513232564892996864
def w193 : Nat := 67818908009165040
def w194 : Nat := 3616990980998308386
def w195 : Nat := 289431334974407748
def w196 : Nat := 360381428761908480
def w197 : Nat := 3684544975424594466
def w198 : Nat := 19215357269263428
def w199 : Nat := 18302908165848628736
def w200 : Nat := 17149707385019826176
def w201 : Nat := 18373277983784500986
def w202 : Nat := 14699749187159851008
def w203 : Nat := 14468089757945101050
def w204 : Nat := 4629771061636907072
def w205 : Nat := 15875430926332779600
def w206 : Nat := 18393901841219077188
def w207 : Nat := 16909585770718358186
def w208 : Nat := 17149894301996591616
def w209 : Nat := 13527593556008217258
def w210 : Nat := 360293467831665920
def w211 : Nat := 14916149568230969088
def w212 : Nat := 3472328296227680304
def w213 : Nat := 1080863910820577280
def w214 : Nat := 3689292520605548544
def w215 : Nat := 18446717689725446144
def w216 : Nat := 18374941570647517184
def w217 : Nat := 281371897561064
def w218 : Nat := 1663823876491515648
def w219 : Nat := 16999939607630703360
def w220 : Nat := 1446804453193946364
def w221 : Nat := 13901180488789977600
def w222 : Nat := 1584985594226737152
def w223 : Nat := 1447059539891649788
def w224 : Nat := 18164420364150832148
def w225 : Nat := 256083130116328
def w226 : Nat := 18158514784117457148
def w227 : Nat := 23736622042119420
def w228 : Nat := 6293595757001834496
def w229 : Nat := 18374403535816097792
def w230 : Nat := 17072279776173812736
def w231 : Nat := 17940361798691125248
def w232 : Nat := 18085042135777344000
def w233 : Nat := 18374403840741932784
def w234 : Nat := 18446720713382423232
def w235 : Nat := 1513278744381374208
def w236 : Nat := 18446740401512512680
def w237 : Nat := 216268439675754240
def w238 : Nat := 18375717834446842370
def w239 : Nat := 65866149587976426
def w240 : Nat := 6053116059857255676
def w241 : Nat := 16861477008801005568
def w242 : Nat := 1513489850613956352
def w243 : Nat := 18446744073340512768
def w244 : Nat := 18374709573694002432
def w245 : Nat := 16861735299544312554
def w246 : Nat := 18158795168239583232
def w247 : Nat := 287948901242044416
def w248 : Nat := 18374964643211836668
def w249 : Nat := 18158791856819798016
def w250 : Nat := 18182250319588906068
def w251 : Nat := 12144132319892512768
def w252 : Nat := 146968051416965802
def w253 : Nat := 504683533848084224
def w254 : Nat := 17940089119807373312
def w255 : Nat := 17870556004450629632
def w256 : Nat := 18413117198488340616
def w257 : Nat := 18446724286795214336
def w258 : Nat := 18206079292129935360
def w259 : Nat := 13889359544787725034
def w260 : Nat := 6052930259571987456
def w261 : Nat := 14767002937602273006
def w262 : Nat := 262705969688302
def w263 : Nat := 18374702976624234240
def w264 : Nat := 17207390840222969548
def w265 : Nat := 12297641735351828480
def w266 : Nat := 14974187289516638208
def w267 : Nat := 18413248040372076424
def w268 : Nat := 4957412933946328268
def w269 : Nat := 18378344610675883788
def w270 : Nat := 13892690936171643084
def w271 : Nat := 47851476196393130
def w272 : Nat := 5533882482476993740
def w273 : Nat := 11529390970613309440
def w274 : Nat := 5832250510525092080
def w275 : Nat := 71495735022846206
def w276 : Nat := 3074316605982386858
def w277 : Nat := 9259542123273814144
def w278 : Nat := 18224071979527891176
def w279 : Nat := 18432331679584275456
def w280 : Nat := 18306584992862309902
def w281 : Nat := 18391641210952105020
def w282 : Nat := 16954727002291260
def w283 : Nat := 18212768828193030336
def w284 : Nat := 2170271413538019930
def w285 : Nat := 18369619934367842304
def w286 : Nat := 18225202294661377260
def w287 : Nat := 18445331179792694010
def w288 : Nat := 1106296001324014170
def w289 : Nat := 17357120220604457184
def w290 : Nat := 18388250265551646768
def w291 : Nat := 2234065791161007872
def w292 : Nat := 18378642586917015054
def w293 : Nat := 345876448026610892
def w294 : Nat := 1076060067208294126
def w295 : Nat := 17153663487987027470
def w296 : Nat := 62167332341734620
def w297 : Nat := 940370290675604940
def w298 : Nat := 6704747192488037388
def w299 : Nat := 13744632839234567870
def w300 : Nat := 4323521613979991040
def w301 : Nat := 14051445245434970880
def w302 : Nat := 23736617803207764
def w303 : Nat := 18161904647186156556
def w304 : Nat := 12321566000276242174
def w305 : Nat := 18423855192256458414
def w306 : Nat := 6126025809783424004
def w307 : Nat := 14954917841429236362
def w308 : Nat := 2233889869300522752
def w309 : Nat := 18369900232523579118
def w310 : Nat := 18372997634089156608
def w311 : Nat := 1011883480445546154
def w312 : Nat := 14449949525479557256
def w313 : Nat := 18373273585737988858
def w314 : Nat := 1011632104599587338
def w315 : Nat := 307445733488084036
def w316 : Nat := 886167116192697420
def w317 : Nat := 14756264943834155208
def w318 : Nat := 3688501078391795760
def w319 : Nat := 14411738713266636800
def w320 : Nat := 2233819500556328704
def w321 : Nat := 16204198715729174752
def w322 : Nat := 14772032181098302720
def w323 : Nat := 17294102948594384640
def w324 : Nat := 17723336826295808240
def w325 : Nat := 15987159432502824140
def w326 : Nat := 4539908800911572736
def w327 : Nat := 18445896337359437052
def w328 : Nat := 18226332609794863344
def w329 : Nat := 922337200464252108
def w330 : Nat := 16927604859336322798
def w331 : Nat := 289360691352306692
def w332 : Nat := 10127624197330734220
def w333 : Nat := 4899991162510656512
def w334 : Nat := 9838338564826909900
def w335 : Nat := 13835269164735971328
def w336 : Nat := 864704322795998208
def w337 : Nat := 13889326430589865164
def w338 : Nat := 18439988678561890304
def w339 : Nat := 16915732135208337600
def w340 : Nat := 71773920054672896
def w341 : Nat := 1458318538962697468
def w342 : Nat := 1531200509040388800
def w343 : Nat := 4556586365084253992
def w344 : Nat := 240938903628414120
def w345 : Nat := 4401490182546996224
def w346 : Nat := 1512361734503726332
def w347 : Nat := 16861734294874029820
def w348 : Nat := 12249790989299875840
def w349 : Nat := 18422158998001723392
def w350 : Nat := 71774650199113386
def w351 : Nat := 18375535298353299456
def w352 : Nat := 71208775305723132
def w353 : Nat := 6221255224851846826
def w354 : Nat := 6222398716945000106
def w355 : Nat := 18369894812274850304
def w356 : Nat := 17149708407222042862
def w357 : Nat := 18440832828614311872
def w358 : Nat := 1530942398685708288
def w359 : Nat := 18445899275117068200
def w360 : Nat := 240661105143644160
def w361 : Nat := 144936428806269674
def w362 : Nat := 16862297253065452034
def w363 : Nat := 18374686483949879040
def w364 : Nat := 4556586193285562112
def w365 : Nat := 18158795172467506176
def w366 : Nat := 16927600443402535104
def w367 : Nat := 18350759637806088706
def w368 : Nat := 4238911656
def w369 : Nat := 18422724872884060674
def w370 : Nat := 18445895255027678208
def w371 : Nat := 6075430665528034304
def w372 : Nat := 14767001915400056320
def w373 : Nat := 14770957958237715456
def w374 : Nat := 17870283325566877696
def w375 : Nat := 17870557069602519288
def w376 : Nat := 17005768118770900992
def w377 : Nat := 17072196900484849824
def w378 : Nat := 504534000266671872
def w379 : Nat := 17940239237504338056
def w380 : Nat := 17149953675624505344
def w381 : Nat := 17216945682169913568
def w382 : Nat := 360348443413067520
def w383 : Nat := 18084988019189401800
def w384 : Nat := 17216961131453612032
def w385 : Nat := 1085102592318504960
def w386 : Nat := 13527405908887011328
def w387 : Nat := 18350756712877325312
def w388 : Nat := 18373840940902164992
def w389 : Nat := 14450010514015174656
def w390 : Nat := 18062513142518968320
def w391 : Nat := 291683718904169676
def w392 : Nat := 18082139425079339520
def w393 : Nat := 216739043481419690
def w394 : Nat := 18206026382371769480
def w395 : Nat := 18398611856975790080
def w396 : Nat := 18229537754910053376
def w397 : Nat := 18278137989935201704
def w398 : Nat := 18374966855136706560
def w399 : Nat := 217298677725659136
def w400 : Nat := 18446462598732840960
def w401 : Nat := 72057589742960640
def w402 : Nat := 18374311181117467306
def w403 : Nat := 18229726849485831936
def w404 : Nat := 12153149397574134012
def w405 : Nat := 12153241395773635752
def w406 : Nat := 18226291996584102912
def w407 : Nat := 260498356497644
def w408 : Nat := 17050888365133589664
def w409 : Nat := 9838387132317104376
def w410 : Nat := 6872316011595390720
def w411 : Nat := 9838394347862163336
def w412 : Nat := 18374705175647490304
def w413 : Nat := 17213020425657839328
def w414 : Nat := 18374950366740541440
def w415 : Nat := 15986934255957377024
def w416 : Nat := 15983518966682279376
def w417 : Nat := 3396328892856938274
def w418 : Nat := 18377512271783528970
def w419 : Nat := 15987177248027172096
def w420 : Nat := 723671108729634570
def w421 : Nat := 12659337080509235200
def w422 : Nat := 4919326022949991668
def w423 : Nat := 12659529495044140800
def w424 : Nat := 4919337361663655748
def w425 : Nat := 6196766165990113280
def w426 : Nat := 6076759957906455804
def w427 : Nat := 17197782431443897344
def w428 : Nat := 6144317044709195724
def w429 : Nat := 12250053549240676044
def w430 : Nat := 12614488001201809920
def w431 : Nat := 4551519824092217130
def w432 : Nat := 1083959766197927850
def w433 : Nat := 18422762114489437320
def w434 : Nat := 18379095568527895050
def w435 : Nat := 14738310889611001770
def w436 : Nat := 18182435037542415444
def w437 : Nat := 14700011601071763114
def w438 : Nat := 18398836449405684804
def w439 : Nat := 18432107379212156928
def w440 : Nat := 48076068626287854
def w441 : Nat := 1081057055499923370
def w442 : Nat := 17076784458133990652
def w443 : Nat := 1082287778378878720
def w444 : Nat := 6125176963905617920
def w445 : Nat := 15402545749803718080
def w446 : Nat := 12176793295623334140
def w447 : Nat := 15948877959487933440
def w448 : Nat := 18229670572478745804
def w449 : Nat := 12288352837779914700
def w450 : Nat := 6125139362893061580
def w451 : Nat := 6849787018337015040
def w452 : Nat := 14974412466062085324
def w453 : Nat := 13811061947366031274
def w454 : Nat := 13889382454143287232
def w455 : Nat := 12297922102227042046
def w456 : Nat := 12369888076039367594
def w457 : Nat := 17269879238550024106
def w458 : Nat := 262413911912106
def w459 : Nat := 12658210811234942890
def w460 : Nat := 14700027294882266352
def w461 : Nat := 6148895926524396612
def w462 : Nat := 18432372086636605632
def w463 : Nat := 14754073788958179312
def w464 : Nat := 18422799643913678506
def w465 : Nat := 4919149413894739028
def w466 : Nat := 18422730374681112490
def w467 : Nat := 57685860384829692
def w468 : Nat := 6869396808222965760
def w469 : Nat := 12658117352746560170
def w470 : Nat := 6148826365234054400
def w471 : Nat := 17197839236681367466
def w472 : Nat := 4543906625191097088
def w473 : Nat := 12659530225188581290
def w474 : Nat := 4919150444686890308
def w475 : Nat := 15924971278159633664
def w476 : Nat := 3674993371882992384
def w477 : Nat := 14757432788391882478
def w478 : Nat := 9857404096456984780
def w479 : Nat := 6144129543616877892
def w480 : Nat := 18446727516610621680
def w481 : Nat := 18374910784321932288
def w482 : Nat := 12297904441321516782
def w483 : Nat := 67555025218437360
def w484 : Nat := 11577242446809702570
def w485 : Nat := 18446479095702163200
def w486 : Nat := 17365598692207165440
def w487 : Nat := 14757451334060670924

def s0_T : Nat := 16782920098433788136
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64,128]
def s0_QM : List Nat := [1,2,4,16]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 16909022812174871208
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[2],[1,2],[],[1,2,1],[1],[2,1]],[3,5,7,9,11,13,14,15],[0,1,2,4,6,8,10,12])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,128,512,2048,8192,16384,32768]
def s1_QM : List Nat := [1,2,4,16,64,256,1024,4096]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[18,14,17,5,13,0,8,22,30,3,37,15,9,28,29,2],[31,35,36,16,38,19,6,4,20,27,11,12,34,41]]
def s1_d_3 : List (List Nat) := [[w0,w4,w3,w267],[w268,w0,w3,w2],[w0,w76,w3,w2],[w178,w0,w4,w3],[w0,w8,w6,w2],[w0,w4,w3,w269],[w0,w270,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w54,w0,w4,w3,w2],[w0,w4,w12,w3,w2],[w271,w0,w4,w3,w2],[w18,w0,w4,w3,w2],[w0,w8,w4,w3,w2],[w0,w4,w3,w6,w2],[w179,w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (decHints s1_P 12 [73667993694565]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 7 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 7) (nx := s1_x_4) (decHints s1_P 24 [7735859502437740721,12955532018260347771,3031186783933]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 16755898088346413192
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,128,2048,8192,16384,32768]
def s2_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [736]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 12141889865927141504
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[7,11,13,15],[0,1,2,3,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [128,2048,8192,32768]
def s3_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 4095 4 12 4096 68736258049 281474976710655 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [992]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 16927037485566454504
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s4_QM : List Nat := [1,2,4,16,256,1024,4096]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [992]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 16764905425042204840
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s5_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [992]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 16755827685242480768
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(281470681808895,5,[0,1,2,3],false),(12297829382473034410,5,[1,2,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(17361376567555522560,4,[0,1,3],false),(17361641481138401520,5,[0,1,3,4],false),(187647121205930,4,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_7
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(0,0,1)]),(7,[]),(0,[(0,1,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[2]],[7,11,13,19,23,30],[3,5,9,10,12,14,17,18,22,26,28])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [128,2048,8192,524288,8388608,1073741824]
def s6_QM : List Nat := [8,32,512,1024,4096,16384,131072,262144,4194304,67108864,268435456]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 10 10 2047 6 11 2048 36046397799139329 (ofL [1152921504606846975,63]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,6,3,4,1,2,5,9,10,7,8,12,15,13,16,11]]
def s6_d_4 : List (List Nat) := [[w272,w0,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 1 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w273,w0,w4,w3,w2,w1],[w274,w0,w4,w3,w2,w1],[w88,w0,w4,w45,w2,w1],[w180,w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 7 [103961728]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 4 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w88,w0,w4,w3,w2,w1],[w0,w4,w45,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 4) (nx := s6_x_5) (decHints s6_P 69 [5067028109447924001,13159960192740579908,8303248695401912848,4922734793255383152,426830401813]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 2 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 2) (nx := s6_x_6) (decHints s6_P 28 [2604526582837182944,3761935144484912096]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 18368756680300883680
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[5,6,9,10,17,19,22,28],[1,2,3,4,8,12,16,18,20,24])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [32,64,512,1024,131072,524288,4194304,268435456]
def s7_QM : List Nat := [2,4,8,16,256,4096,65536,262144,1048576,16777216]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_6 : List (List Nat) := [[w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [102368]) s7_cfg (LevelN_nil true s7_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 16918030148870662856
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 16764904703487698944
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (281470681808895,5,[3,0,1,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,4,[0,3,1,4],false),(18446462603027742720,5,[0,1,2,3],false),(281470681808895,5,[3,0,1,2],false),(14757395258967641292,4,[0,3,2,4],false),(280375465148160,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[1],[]],[11,13,19,21,23,30],[3,4,5,7,8,9,12,17,18,22,26,28])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2048,8192,524288,2097152,8388608,1073741824]
def s9_QM : List Nat := [8,16,32,128,256,512,4096,131072,262144,4194304,67108864,268435456]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 5 5 4095 6 12 4096 (ofL [281543712968705,1]) (ofL [1152921504606846975,4095]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,4,3,0,1,5,8,9,6,10]]
def s9_d_4 : List (List Nat) := [[w83,w0,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w54,w0,w4,w3,w2,w1],[w18,w0,w4,w3,w2,w1],[w0,w8,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 1) (nx := s9_x_4) (decHints s9_P 5 [132179]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 3 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 3) (nx := s9_x_5) (decHints s9_P 30 [296676693533618726,4468099824325042985,4]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 18368211356893118184
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[1,0],[],[0,1,2],[0,1,2,1],[1,2],[1,2,1],[2],[1],[2,1],[0,1],[0,2,1],[1,0,2,1]],[3,5,6,7,9,10,11,12,13,14,15],[0,1,2,4,8])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s10_QM : List Nat := [1,2,4,16,256]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,1,0,3,13,4,7,10,16,19,8,24,23,9,5,11],[12,14,15]]
def s10_d_3 : List (List Nat) := [[w0,w6,w77,w181],[w275,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 3 [274]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w4,w3,w28,w77],[w0,w4,w3,w59,w2],[w178,w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 6 [6488325]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w4,w12,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 23 [1808195267687616992,3483674741666]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 1 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 1) (nx := s10_x_5) (decHints s10_P 24 [1370695314347983792,888071216894484]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 17215272259831787240
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768]
def s11_QM : List Nat := [1,2,4,16,256,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [736]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 16927034290110785536
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (12297829382473034410,5,[3,4,1,2],false) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (71777214294589695,5,[4,0,1,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (281470681808895,5,[3,0,1,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(2459565876494606882,4,[2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(12297829382473034410,5,[3,4,1,2],false),(71777214294589695,5,[4,0,1,2],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,5,[3,0,1,2],false),(18446462603027742720,5,[0,1,2,3],false),(723401728380766730,4,[1,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[11,13,14,19,21,22,25],[3,5,6,9,10,12,17,18,20,24])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2048,8192,16384,524288,2097152,4194304,33554432]
def s12_QM : List Nat := [8,32,64,512,1024,4096,131072,262144,1048576,16777216]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 9 9 1023 7 10 1024 (ofL [1127000493261825,1]) (ofL [1152921504606846975,1023]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,3,2,4,5,0,6,7,8,9]]
def s12_d_6 : List (List Nat) := [[w0,w4,w3,w6,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 23 [9044445564839173,1735799875]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 1 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 1) (nx := s12_x_6) (decHints s12_P 40 [1663539184600749328,3621563085321412752,1128489586]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 18369900172394036960
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[5,6,9,10,12,17,18,28],[1,2,4,8,16,20,24])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,512,1024,4096,131072,262144,268435456]
def s13_QM : List Nat := [2,4,16,256,65536,1048576,16777216]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 8 7 128 567382630219905 72057594037927935 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1760]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 18368189366660557544
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s14_B s10_B s10_L (by decide +kernel)
def s14_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,5,6,9,14,22,25,26,28],[1,2,4,10,12,18,20,24])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32,64,512,16384,4194304,33554432,67108864,268435456]
def s14_QM : List Nat := [2,4,16,1024,4096,262144,1048576,16777216]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_7 : List (List Nat) := [[w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [110560]) s14_cfg (LevelN_nil true s14_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 16753646254172465280
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,4,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[2,1,0],[],[1,0,2,1],[2],[1,0,2,1,0],[0],[0,2],[1],[2,1],[0,1],[0,2,1]],[7,11,13,14,15],[0,1,2,3,4,5,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [128,2048,8192,16384,32768]
def s15_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,0,3,2,7,11,13,4,17,9,15,21,24,5,12,14],[6]]
def s15_d_3 : List (List Nat) := [[w276,w4,w3,w2],[w54,w88,w8,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 3 [1]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w277,w0,w4,w3,w2],[w180,w0,w4,w3,w2],[w54,w88,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 6 [4268403]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w54,w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 25 [1153065773936410625,1215755755664]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 1 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 1) (nx := s15_x_5) (decHints s15_P 24 [1586115548755791915,38644793559826]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 18368774315436605162
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s16_QM : List Nat := [1,4,16,256]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 15 12 4 16 18764998447377 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [992]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 18368186892759394472
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(3674993371882992384,4,[0,2,4],false),(71777214294589695,5,[0,1,2,4],false),(3689292520605548544,4,[0,2,3],false),(1080880403494997760,4,[0,1,4],false),(18446462603027742720,7,[0,1,2,3],false),(18374966859414961920,7,[0,1,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(6148914691236517205,7,[1,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(281470681808895,5,[0,1,2,3],false),(14757395258967641292,5,[0,2,3,4],false),(6124988953138320640,4,[1,2,4],false),(71776119077928960,4,[0,1,2],false),(5787213827046133840,4,[1,3,4],false),(4919131752989213764,4,[2,3,4],false),(1085086035472220160,4,[0,1,3],false),(280375465148160,4,[0,1,2],false),(6148820867675914240,4,[1,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(8,[(0,1,2),(0,4,3)]),(16,[]),(17,[]),(5,[(1,0,2),(1,1,2)]),(8,[(0,0,2),(0,0,1)]),(18,[]),(8,[(0,0,2),(3,4,1)]),(5,[(1,0,1),(1,4,2)]),(5,[(1,0,2),(2,4,1)]),(5,[(1,0,1),(2,4,2)]),(8,[(0,2,3),(3,4,0)]),(5,[(1,0,1),(1,0,2)]),(8,[(0,1,3),(3,4,0)]),(8,[(0,0,1),(0,4,3)]),(4,[(1,0,1),(2,4,2)]),(5,[(1,0,1),(1,0,3)]),(4,[(1,0,3),(1,0,1)]),(5,[(1,0,2),(1,2,3)]),(8,[(0,0,2),(0,4,3)]),(5,[(1,0,1),(1,4,3)]),(5,[(1,0,1),(2,4,3)]),(4,[(1,0,1),(2,4,3)]),(5,[(1,1,2),(2,4,0)]),(8,[(0,2,3),(0,0,3)]),(5,[(1,1,2),(2,4,3)]),(5,[(1,1,2),(1,2,3)]),(5,[(1,2,3),(1,4,1)]),(8,[(0,0,2),(0,2,3)]),(5,[(1,0,3),(1,1,3)]),(5,[(1,0,3),(2,4,2)]),(5,[(1,1,3),(2,4,0)]),(5,[(1,1,3),(1,2,3)]),(5,[(1,1,3),(2,4,2)]),(4,[(1,0,2),(1,1,2)]),(8,[(0,0,1)]),(4,[(1,1,2),(1,4,0)]),(5,[(1,0,1)]),(8,[(0,0,2)]),(5,[(1,0,2)]),(8,[(0,2,3)]),(4,[(1,0,1)]),(8,[(0,1,2)]),(5,[(1,1,2)]),(8,[(0,0,3)]),(4,[(1,1,2),(2,4,0)]),(4,[(1,1,2)]),(8,[(0,1,3),(3,4,2)]),(5,[(1,0,3)]),(5,[(1,1,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[1],[3],[1,3]],[3,5,7,11,13,14,19,21,22,23,25,26,27,28,29,30],[1,2,6,8,9,10,12,17,18,20,24])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,128,2048,8192,16384,524288,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824]
def s17_QM : List Nat := [2,4,64,256,512,1024,4096,131072,262144,1048576,16777216]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 65 65 2047 16 11 2048 (ofL [36046397799139329,1126449931223104,35201560350722]) (ofL [1152921504606846975,1152921504606846975,72057594037927935]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[6,11,1,15,0,9,7,14,5,8,2,10,4,12,3,21],[13,17,18,55,52,53,65,50,58,77,26,66,70,68,75,76],[137,120,80,82,89,91,92,124,115,56,67,74,79,81,86,25],[98,128,144,61,69,99,71,73,84,145,90,126,103,107,108,113],[114,127,129,136,106,83,119,95,30,102,34,100,110,116,118,122],[123,134,135,138,139,140,141,40,149,150,156,161,168,179,189,97],[72,78,85,96,87,153,125,23,93,28,225,111,109,38,133,143],[148,151,152,154,155,157,94,171,172,43,175,177,180,104,88,200],[204,101,181,19,194,22,205,219,226,190,234,117,121,130,131,132],[142,147,158,285,162,164,165,166,167,174,169,178,182,188,318,176],[195,112,192,447,448,202,334,213,215,468,206,27,224,207,209,31],[105,36,231,368,369,382,383,386,387,270,146,193,373,537,542,546],[160,306,184,187,240,54,258,269,57,277,159,268,319,173,646,62],[198,199,660,274,256,203,361,214,216,217,196,16,20,24,454,333],[29,472,229,341,32,33,35,350,37,487,39,374,375,370,371,372],[41,278,42,235,284,538,289,541,419,545,236,298,301,428,44,45],[308,310,186,312,46,47,313,48,314,49,528]]
def s17_d_3 : List (List Nat) := [[w0,w278,w2,w1],[w0,w22,w49,w60],[w0,w6,w279,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [4]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 3 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w4,w17,w55,w2,w1],[w0,w4,w280,w2,w1],[w182,w0,w4,w3,w10],[w37,w4,w111,w2,w1],[w4,w35,w61,w3,w20],[w62,w4,w3,w89,w1],[w4,w17,w20,w60,w10],[w12,w183,w2,w20,w1],[w137,w0,w4,w7,w10],[w0,w184,w6,w2,w1],[w13,w0,w6,w70,w1],[w9,w6,w2,w20,w1],[w0,w6,w2,w185,w1],[w112,w0,w6,w2,w1],[w0,w6,w2,w281,w1],[w282,w0,w6,w2,w1],[w8,w6,w186,w2,w1],[w0,w283,w6,w2,w1],[w0,w14,w6,w70,w1],[w0,w8,w55,w2,w1],[w187,w0,w6,w2,w1],[w0,w6,w49,w60,w10],[w188,w4,w3,w7,w10],[w284,w0,w4,w2,w1],[w0,w113,w3,w285,w2],[w4,w42,w3,w64,w7],[w0,w4,w3,w114,w7],[w138,w0,w4,w3,w7],[w0,w286,w2,w287,w1],[w288,w0,w4,w2,w1],[w0,w115,w289,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 3) (nx := s17_x_3) (decHints s17_P 18 [14971104404603386402,12900875582273]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 31 = s17_d_4.length := rfl
def s17_d_5_0 : List (List Nat) := [[w4,w17,w6,w2,w20,w1],[w32,w0,w17,w6,w2,w1],[w62,w0,w3,w6,w2,w1],[w27,w0,w4,w17,w2,w1],[w0,w4,w17,w2,w290,w1],[w21,w12,w3,w2,w20,w1],[w62,w21,w0,w3,w2,w1],[w71,w189,w0,w3,w2,w1],[w291,w0,w4,w12,w3,w1],[w76,w42,w3,w17,w2,w1],[w0,w76,w25,w3,w116,w1],[w4,w3,w59,w2,w20,w1],[w32,w0,w3,w59,w2,w1],[w182,w0,w4,w3,w2,w1],[w190,w189,w0,w3,w2,w1],[w37,w0,w4,w35,w45,w1],[w37,w4,w12,w89,w2,w1],[w37,w0,w4,w191,w2,w1],[w37,w65,w0,w4,w2,w1],[w37,w0,w4,w45,w7,w1],[w0,w4,w3,w2,w292,w1],[w37,w4,w3,w2,w20,w1],[w32,w37,w0,w3,w2,w1],[w293,w0,w3,w17,w2,w1],[w0,w4,w35,w61,w3,w7],[w4,w35,w12,w3,w89,w1],[w4,w35,w12,w3,w20,w1],[w4,w42,w17,w117,w2,w1],[w71,w12,w3,w64,w2,w1],[w113,w12,w3,w89,w2,w1],[w139,w4,w42,w17,w2,w1],[w4,w42,w3,w17,w7,w1],[w118,w0,w4,w3,w7,w2],[w4,w100,w3,w17,w2,w1],[w294,w0,w4,w3,w2,w1],[w62,w0,w4,w45,w3,w1],[w4,w17,w2,w20,w60,w1],[w32,w12,w3,w2,w20,w1],[w115,w12,w3,w2,w20,w1],[w101,w4,w17,w2,w20,w1],[w137,w0,w4,w7,w2,w1],[w0,w4,w295,w3,w2,w1],[w32,w0,w51,w3,w2,w1],[w296,w0,w4,w3,w2,w1],[w32,w52,w0,w6,w2,w1],[w27,w18,w0,w3,w2,w1],[w18,w4,w3,w111,w2,w1],[w297,w0,w4,w3,w2,w1],[w0,w4,w184,w3,w2,w1],[w66,w0,w8,w6,w2,w1],[w140,w0,w4,w3,w2,w1],[w15,w66,w4,w3,w2,w1],[w298,w0,w4,w3,w2,w1],[w29,w0,w8,w6,w2,w1],[w15,w29,w4,w3,w2,w1],[w13,w0,w8,w6,w7,w1],[w13,w0,w4,w3,w70,w1],[w15,w13,w4,w3,w7,w1],[w13,w0,w4,w3,w141,w1],[w0,w40,w9,w6,w2,w1],[w192,w0,w9,w6,w2,w1],[w0,w9,w6,w7,w2,w1],[w4,w9,w3,w2,w20,w1],[w0,w4,w3,w2,w185,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 31) (nx := s17_x_4) (decHints s17_P 95 [2607314951358472379,5849063627331581963,8097478425646905809,11579916469418652212,5976470407776158985,11802299653050926797,13421655170560243772,12758329064964776702,129]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w112,w0,w4,w3,w2,w1],[w33,w0,w299,w8,w2,w1],[w90,w33,w0,w8,w2,w1],[w300,w33,w0,w6,w2,w1],[w33,w0,w301,w6,w2,w1],[w33,w0,w6,w7,w2,w1],[w0,w8,w72,w6,w2,w1],[w38,w0,w8,w6,w2,w1],[w0,w8,w14,w6,w7,w1],[w0,w8,w6,w2,w20,w1],[w0,w6,w7,w2,w70,w1],[w0,w6,w2,w70,w1],[w27,w0,w8,w6,w2,w1],[w142,w0,w4,w3,w2,w1],[w187,w0,w4,w3,w2,w1],[w302,w0,w4,w3,w2,w1],[w32,w15,w0,w3,w2,w1],[w4,w3,w6,w186,w2,w1],[w0,w4,w3,w14,w26,w7],[w0,w4,w3,w55,w2,w1],[w0,w6,w2,w49,w60,w1],[w32,w0,w6,w2,w60,w1],[w32,w193,w0,w6,w2,w1],[w0,w119,w3,w6,w2,w1],[w0,w4,w303,w6,w2,w1],[w188,w4,w3,w7,w2,w1],[w0,w304,w4,w3,w2,w1],[w73,w4,w3,w2,w20,w1],[w0,w4,w3,w2,w305,w1],[w306,w0,w4,w3,w2,w1],[w0,w4,w307,w3,w2,w1],[w143,w4,w3,w89,w2,w1],[w144,w4,w3,w64,w2,w1],[w71,w194,w0,w3,w2,w1],[w308,w0,w4,w102,w3,w1],[w0,w113,w3,w309,w2,w1],[w0,w4,w42,w3,w310,w2],[w195,w194,w0,w3,w2,w1],[w196,w0,w4,w3,w64,w7],[w4,w42,w3,w64,w2,w1],[w0,w4,w3,w114,w2,w1],[w311,w0,w4,w3,w2,w1],[w0,w25,w4,w3,w64,w7],[w91,w4,w102,w3,w2,w1],[w312,w4,w3,w111,w2,w1],[w4,w100,w3,w313,w2,w1],[w314,w4,w100,w3,w2,w1],[w315,w4,w3,w111,w2,w1],[w138,w0,w4,w3,w2,w1],[w0,w4,w3,w92,w7],[w145,w4,w3,w2,w20,w1],[w119,w4,w3,w2,w20,w1],[w32,w197,w0,w3,w2,w1],[w0,w4,w183,w2,w20,w1],[w316,w0,w3,w2,w20,w1],[w0,w115,w3,w2,w146,w1],[w0,w317,w3,w2,w20,w1],[w137,w0,w4,w2,w20,w1],[w198,w197,w0,w3,w2,w1],[w32,w318,w0,w3,w2,w1],[w32,w0,w120,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 31) (nx := s17_x_4) (decHints s17_P 139 [3662688862097782319,15928867675789389964,6676357659974975649,11665636871769967119,1244421587461735492,4405251618806413359,124010550853829124,12751217339202627841,15762977048005838907,13164649947196596991,13531852099020827904,3002330279907406257,1131244361415323833,3002401020]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := (s17_d_5_0 ++ s17_d_5_1)
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append s17_l_5_0 s17_l_5_1)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 125 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w0,w76,w6,w2,w1],[w0,w4,w17,w6,w7,w2,w1],[w21,w0,w35,w12,w3,w2,w1],[w21,w0,w12,w3,w7,w2,w1],[w71,w0,w4,w3,w17,w2,w1],[w37,w0,w25,w4,w3,w2,w1],[w0,w319,w4,w3,w17,w2,w1],[w320,w0,w4,w12,w3,w2,w1],[w0,w76,w25,w3,w17,w2,w1],[w24,w0,w4,w321,w12,w2,w1],[w0,w76,w4,w3,w116,w2,w1],[w0,w4,w3,w199,w1],[w0,w4,w3,w59,w7,w2,w1],[w0,w4,w322,w3,w17,w2,w1],[w37,w0,w4,w35,w3,w2,w1],[w37,w0,w4,w12,w45,w2,w1],[w37,w0,w4,w45,w2,w1],[w37,w0,w4,w3,w7,w2,w1],[w190,w0,w4,w3,w17,w2,w1],[w0,w4,w200,w12,w3,w2,w1],[w121,w0,w4,w3,w17,w2,w1],[w0,w4,w35,w61,w3,w2,w1],[w0,w25,w4,w3,w116,w17,w1],[w0,w4,w35,w12,w3,w7,w1],[w25,w4,w42,w3,w17,w2,w1],[w4,w42,w3,w17,w2,w1],[w0,w25,w4,w17,w117,w2,w1],[w71,w0,w12,w78,w3,w2,w1],[w71,w0,w12,w3,w2,w1],[w0,w25,w4,w3,w201,w2,w1],[w118,w0,w4,w78,w3,w2,w1],[w118,w0,w4,w12,w3,w2,w1],[w118,w0,w4,w3,w2,w1],[w0,w202,w4,w3,w17,w2,w1],[w65,w0,w4,w12,w3,w2,w1],[w0,w25,w4,w3,w17,w7,w1],[w0,w203,w4,w3,w17,w2,w1],[w0,w103,w4,w3,w17,w2,w1],[w4,w12,w3,w7,w2,w20,w1],[w4,w12,w3,w2,w20,w1],[w0,w4,w17,w7,w2,w60,w1],[w32,w0,w12,w3,w7,w2,w1],[w32,w0,w12,w3,w2,w1],[w0,w4,w3,w7,w2,w146,w1],[w62,w0,w4,w12,w3,w2,w1],[w62,w0,w4,w3,w7,w2,w1],[w62,w0,w4,w3,w2,w1],[w32,w0,w4,w3,w17,w2,w1],[w204,w0,w6,w2,w1],[w0,w4,w51,w3,w7,w2,w1],[w18,w0,w3,w6,w7,w2,w1],[w0,w25,w4,w205,w3,w2,w1],[w18,w0,w45,w3,w93,w2,w1],[w18,w0,w4,w191,w3,w2,w1],[w65,w18,w0,w4,w3,w2,w1],[w18,w0,w4,w45,w3,w7,w1],[w18,w0,w4,w323,w3,w2,w1],[w0,w4,w3,w7,w2,w206,w1],[w18,w0,w3,w7,w2,w49,w1],[w32,w52,w0,w4,w3,w2,w1],[w0,w25,w4,w3,w324,w2,w1],[w24,w0,w4,w325,w3,w2,w1],[w66,w0,w8,w4,w3,w2,w1],[w66,w0,w4,w3,w6,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 125) (nx := s17_x_5) (decHints s17_P 614 [360391538578031360,14070295454701446494,1943390291074437808,1181433839109575921,9724684652705154224,8180110276030327190,5842360610143130546,2167287180143198981,2730762548732109285,3391957044504513566,7319400729910411798,13151273057939420544,8939947447723685154,6129811983186457933,9392027589449920396,15387835591472230834,15009091400317646589,13078941979930302721,3101655788795624228,14462452317503814082,18143133299701913626,17294051487101681894,27140411261662198,9438034124130939702,15199965427502137471,6552896406165024303,5711702370432712705,10499387929749098890,1232589439512439040,17595372092850209307,9151735577351642576,13407044227878138914,3940410771483855651,2425117133537539147,16348345164207782741,2082055777098371249,2498439291973144816,795882531149849727,6967672424623028655,291364189342997167,10592096889800165641,9349390909500492578,9807453023366777775,6152085354931715867,17273586175733957046,12667207927287504833,4759936227053209181,3450705106476993035,9372851820024634944,2256145307973131019,10394132224376455455,5436377060882919425,2459449491351274247,4540208302426963979,1516389171966536529,94839629836460977,364547421289648741]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w21,w66,w0,w4,w3,w2,w1],[w29,w0,w8,w4,w3,w2,w1],[w29,w0,w4,w3,w6,w2,w1],[w21,w29,w0,w4,w3,w2,w1],[w13,w0,w8,w6,w2,w1],[w13,w0,w8,w4,w3,w7,w1],[w15,w13,w4,w3,w2,w1],[w13,w0,w4,w3,w6,w7,w1],[w21,w13,w0,w4,w3,w7,w1],[w13,w0,w79,w4,w3,w7],[w0,w8,w9,w6,w2,w1],[w0,w9,w6,w2,w1],[w0,w4,w40,w9,w3,w2,w1],[w192,w0,w4,w9,w3,w2,w1],[w0,w4,w9,w3,w7,w2,w1],[w0,w8,w6,w2,w1],[w0,w4,w207,w3,w2,w1],[w4,w207,w3,w2,w1],[w326,w0,w4,w3,w1],[w33,w0,w4,w3,w2,w1],[w33,w0,w4,w2,w1],[w33,w0,w8,w6,w2,w1],[w33,w0,w8,w2,w1],[w33,w0,w6,w2,w1],[w0,w8,w14,w6,w2,w1],[w0,w8,w6,w7,w2,w1],[w0,w8,w4,w3,w2,w20,w1],[w0,w4,w3,w7,w2,w70,w1],[w0,w4,w3,w2,w70,w1],[w15,w0,w4,w3,w7,w2,w1],[w0,w4,w3,w72,w6,w2,w1],[w38,w0,w4,w3,w6,w2,w1],[w0,w4,w3,w14,w26,w2,w1],[w0,w4,w3,w14,w6,w7,w1],[w0,w4,w3,w57,w2,w1],[w0,w4,w3,w6,w2,w20,w1],[w0,w4,w6,w7,w2,w60,w1],[w32,w0,w3,w6,w7,w2,w1],[w32,w0,w3,w6,w2,w1],[w0,w4,w3,w7,w2,w327,w1],[w27,w0,w4,w3,w6,w2,w1],[w27,w0,w4,w3,w7,w2,w1],[w27,w0,w4,w3,w2,w1],[w0,w73,w4,w3,w7,w2,w1],[w0,w4,w3,w7,w2,w141,w1],[w0,w4,w3,w2,w141,w1],[w21,w0,w4,w3,w2,w20,w1],[w21,w0,w3,w7,w2,w49,w1],[w21,w0,w3,w2,w49,w1],[w0,w4,w42,w3,w117,w2,w1],[w71,w0,w4,w3,w64,w2,w1],[w139,w0,w25,w4,w3,w2,w1],[w0,w113,w4,w3,w89,w2,w1],[w0,w4,w42,w3,w201,w2,w1],[w139,w0,w4,w42,w3,w2,w1],[w195,w0,w4,w3,w64,w2,w1],[w0,w4,w208,w102,w3,w2,w1],[w196,w0,w4,w3,w64,w2,w1],[w0,w25,w4,w3,w64,w2,w1],[w24,w0,w4,w102,w3,w2,w1],[w0,w4,w42,w3,w7,w1],[w143,w0,w4,w45,w3,w2,w1],[w0,w144,w4,w78,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 125) (nx := s17_x_5) (decHints s17_P 978 [4702276948067824,13236380785544200827,12828415762907508978,17524369474025898164,4846774997101816400,4761987276660458292,5842162887954623563,4753394622496109365,3946313445764964927,5414768360904176183,4806514267803329403,13237481120724334260,8877589387693831351,262127089106289475,4832707689836708611,11737301895117662750,18059645281079445219,14718613109614175003,11832661850107429448,1948794368042016783,1154578597747372036,2442708025742333408,11035676613319715358,16635738612019867826,16303842496032153121,2189277313901141505,41439624297455115,1953167132012183809,77089394481238027,7306352627418202368,11665448939093374309,16365594925866278942,221010852351450689,3576316880896001028,2207295985388221023,16455601333558587872,17527803341919239729,6779574532526025383,4629756581742528031,14410013709597688852,4044008169106314257,4639257560890492175,1666101240647514399,11809751967366650655,9364495483053760756,13278893465831167504,4321841530979573569,12988663907955635124,13266374948581101891,9346125398781584513,17446718116529863986,17455925724141895489,9348381423715873783,839951302852612001,6850434101175279396,3567276807308584374,799733154590328194,5529264711432608539,1716245250375687979,13790217931610783007,17585186717674107205,12771940725980061811,9507856036281716446,436879433702423583,17996931360701395442,9346658489256738195,13915851235297821112,2893461546445278194,17877955404374412059,12060527924996949140,1591534354102632847,13771868785826969627,813915615515386546,1383731750589825308,7148078133410873889,7589501848386257633,675272966524203055,8171697923978907795,17512351649189590706,1107950061468411323,4831340958211424092,8155972692840002120,18176389630280129520,4911270242450887635,16425166751571390242,11683379445114282888,3903259994858917403,1088150306198753168,453727853]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w0,w144,w4,w3,w2,w1],[w0,w4,w100,w3,w2,w1],[w4,w100,w3,w2,w1],[w0,w4,w328,w2,w1],[w329,w0,w3,w2,w1],[w0,w4,w3,w92,w2,w1],[w0,w25,w4,w78,w3,w7],[w0,w91,w79,w4,w3,w2,w1],[w0,w25,w3,w49,w1],[w24,w0,w209,w4,w3,w2,w1],[w0,w4,w330,w3,w2,w1],[w0,w4,w3,w2,w20,w49,w1],[w32,w0,w4,w3,w2,w20,w1],[w101,w0,w4,w3,w7,w2,w1],[w0,w115,w4,w3,w2,w20,w1],[w0,w4,w3,w2,w20,w146,w1],[w198,w0,w4,w3,w2,w20,w1],[w101,w0,w4,w3,w2,w20,w1],[w145,w0,w4,w3,w7,w2,w1],[w0,w4,w3,w2,w49,w60,w1],[w32,w0,w4,w3,w2,w60,w1],[w147,w0,w4,w3,w7,w2,w1],[w0,w119,w4,w3,w7,w2,w1],[w0,w4,w120,w3,w7,w2,w1],[w32,w193,w0,w4,w3,w2,w1],[w0,w119,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 125) (nx := s17_x_5) (decHints s17_P 377 [804035886978798304,6769178384477657883,649046875940060943,52231967439476073,16293178201825398750,135703971873546417,6476209297257784606,801115059169387102,358588095654127134,4647860254649987355,12975347376683576132,11798375099814643446,1953220467457211306,15272752764571777860,3612504973436730119,16290102465556242718,16156000924268633617,9809214992628123553,17488274433271509170,3115631333179788066,3098919308840611985,1956929672961789455,17370149724889871627,8714661752823205654,12861426005177213680,3137021097598978818,13270141250835730274,1453853013665051056,93114487440388619,16281550661635584177,2909401273376843504,18092363572212730651,3670787398543014681,17310459328970104592,450081990000971969,12732388794752342318,1945153969]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := (s17_d_6_0 ++ (s17_d_6_1 ++ s17_d_6_2))
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append s17_l_6_0 (LevelN_append s17_l_6_1 s17_l_6_2))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 153 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w18,w4,w12,w3,w2,w1],[w0,w8,w4,w12,w3,w2,w1],[w0,w4,w17,w6,w2,w1],[w21,w0,w4,w12,w3,w2,w1],[w21,w0,w12,w3,w2,w1],[w0,w25,w4,w12,w3,w2,w1],[w0,w76,w4,w3,w17,w2,w1],[w0,w76,w4,w3,w2,w1],[w0,w4,w3,w59,w2,w1],[w37,w0,w4,w12,w3,w2,w1],[w37,w0,w4,w3,w2,w1],[w331,w0,w4,w3,w2,w1],[w0,w4,w35,w12,w3,w2,w1],[w0,w4,w35,w3,w2,w1],[w210,w0,w4,w3,w2,w1],[w0,w25,w4,w3,w17,w2,w1],[w24,w0,w4,w12,w3,w2,w1],[w0,w4,w12,w3,w7,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 153) (nx := s17_x_6) (decHints s17_P 967 [1792450285111477481,16182438295024821406,4623790572278308881,1519401997315998896,10760036169578845204,6608193930416182677,6166999496605914373,5759251041902022745,3098771972956947352,5594384049680448,1519419585459130385,8616238827584492564,1978051600650699,8171626988582433651,6805397640432450657,1432162276165854252,721895427295703083,9809152334272462865,6140507010348720545,1527674209896322421,5446855256173128637,5788624285762510667,16120386324483001648,6733408471171290386,57172444488699994,5623371080614237488,146375783999377561,13497288130502335232,6510608933804066528,1577125262089130468,1261373075625416158,12759174554173170056,17523752178688266673,1660018015515720130,10337088770597941526,1663849247301243186,1085791780299939134,5789194079559973917,9607604141976784985,3509741522353726853,6284552515307328273,9736203282757522705,16561973220800057585,3316619984799848641,12689736383771181061,8319119510743288577,10453191067009015923,18163326298660876435,1241013764183108369,5624415542221425629,6562818953676984785,2526864308229085425,2498154958823791401,2961158207255487131,4702059350733179160,12835840674769479201,16551462134239861537,5859552926210141729,815632136530964048,2442391847392137703,14607740014459509534,16407522990850023385,8227501842588938928,385971513045691894,2512923027635887877,3738601169698018108,4562038730264743120,12175519607136922411,11137122567010628232,1247804235531225463,5438579747745639927,15269251433888951799,13236791953019190112,4806514167999084214,13369940787064256836,14191601882342406584,1301418178262274092,2512229643570594986,2379010143962607857,9358243122664060145,17343839072831975610,16072774843505295117,16335880479991586715,11622003888]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w204,w0,w4,w3,w2,w1],[w0,w4,w51,w3,w2,w1],[w332,w0,w4,w3,w2,w1],[w333,w0,w4,w3,w2,w1],[w0,w94,w4,w3,w2,w1],[w18,w0,w3,w6,w2,w1],[w21,w18,w0,w3,w2,w1],[w18,w0,w4,w45,w3,w2,w1],[w24,w18,w0,w4,w3,w2,w1],[w18,w0,w4,w3,w7,w2,w1],[w0,w4,w122,w3,w2,w1],[w334,w0,w4,w3,w2,w1],[w66,w0,w4,w3,w2,w1],[w29,w0,w4,w3,w2,w1],[w13,w0,w8,w4,w3,w2,w1],[w13,w0,w4,w3,w6,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 153) (nx := s17_x_6) (decHints s17_P 923 [2342012545379912448,16581691634392084480,4680928906624382001,1806838529886415328,7053022078322284817,9331776809560283873,7449254711008473361,10393018467593185127,2162009922652340336,121597329533829273,3906696756762554395,8529261676484572983,4470297627316352630,1946030028584517637,3594623721196617904,4819448231882525242,2771791741820498578,149201537966678642,1955167410285871766,13092494525732692402,2839346280950773430,7133759050394702110,1267168472249598771,1374463607605063225,40700622003297299,5622601211154981008,8319119876378811910,14479923856102581358,4794123951567733763,10348585386539201643,12877885921533751565,8764531864316802930,3833530875787029291,5149585869693845621,6154018582547100855,7959118058247850022,5404846505380656171,2463539588777386043,4733477496186765860,11004900506040212251,5904505931741836427,9119634347937301507,16335880462190638188,9336299445191132336,16221458103028384145,9336262542397727013,2382880407658008961,16094558316603255595,12689746282230259889,576467349461141761,11024841581865271816,5419153387142793984,4664849652782249139,16479809079591242526,2315168105450578096,10028121288106911014,12817960508584594219,11609707060062646752,16293472725918331362,1302106068807168658,9408550008469479938,5416505626159977090,13020102383087274795,2909120795880321202,12732206159688829726,12682774315437962420,6922314113825778498,10714590911355106901,9818466724943710667,3744522864447201864,76618669445559095,3652720637840090454,2176841569098609451,8301052694864935225,4073561350565933887,3861550145436450]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w21,w13,w0,w4,w3,w2,w1],[w24,w13,w0,w4,w3,w1],[w13,w0,w79,w4,w3,w2,w1],[w24,w84,w0,w4,w3,w2,w1],[w13,w0,w4,w3,w7,w1],[w0,w8,w4,w9,w3,w2,w1],[w0,w4,w9,w3,w2,w1],[w21,w0,w8,w3,w2,w1],[w21,w0,w4,w3,w2,w1],[w0,w335,w4,w3,w2,w1],[w104,w0,w4,w3,w2,w1],[w0,w8,w4,w3,w6,w2,w1],[w0,w8,w4,w6,w2,w1],[w0,w8,w6,w2,w1],[w0,w8,w4,w3,w7,w2,w1],[w15,w0,w4,w3,w2,w1],[w21,w0,w4,w6,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 153) (nx := s17_x_6) (decHints s17_P 959 [8728662654860357664,13196242385575823255,3703460831153126260,8305613439749498639,11034422016566588215,2459847835736236690,2751180988480366728,2193787097295234606,194290487500210756,7736051791538688256,12902242333581052723,2573653578799596361,4849052085576304772,13209257012920562779,8752623489482446004,8192242024015428147,5165645572006943515,13219950462079493462,9834589963054184373,10500461849922383400,2428032952457306546,12878239640808108722,13093286494936901928,2158851564787774642,13022192936255955490,2159390407361279412,2401863207701298,10594437379704376835,17739127020392285024,8622250301718673,4847058899773349939,3461350619833082827,3472335170084221705,3107227091064991792,1990793822805656708,8536140393100014010,564639442699699263,432449407510644606,10376417305747121758,12682172286950707936,6151917572035975937,6775170890137548598,17080185141991986774,16293570318022277104,1954001489007484577,16166829681935495195,10530052074700430953,7386609369850479104,4614819292014321664,6566850936779814404,4620695418320214954,4765853655412926016,3915141077202567714,4629792711505871633,72340173121167520,4703276872025243905,4525453226385825,9082950189410300385,281479271743489,17310182829411157729,17555932892317684544,290270399686474525,13555255717664524804,3117602224738660769,16115602702355480372,18383482711127115953,2919601550147993763,12973492955451011252,7305370828215190515,1230788800682869685,4120887500744024467,1959544173551433778,17573923513597767859,1375026818174870385,6870055789211620115,216212348172444663,1152947757879688510,16455614140544049950,1]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w0,w25,w4,w3,w6,w2,w1],[w0,w4,w3,w14,w6,w2,w1],[w0,w4,w3,w14,w2,w1],[w148,w0,w4,w3,w2,w1],[w0,w4,w3,w6,w7,w2,w1],[w0,w73,w4,w3,w2,w1],[w0,w8,w4,w3,w2,w1],[w0,w4,w3,w6,w2,w1],[w336,w0,w4,w3,w2,w1],[w0,w4,w211,w3,w2,w1],[w21,w212,w0,w4,w3,w2,w1],[w21,w212,w0,w4,w2,w1],[w21,w0,w4,w45,w3,w2,w1],[w21,w0,w4,w3,w7,w2,w1],[w0,w25,w4,w42,w3,w2,w1],[w0,w4,w42,w3,w2,w1],[w0,w25,w4,w3,w117,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 153) (nx := s17_x_6) (decHints s17_P 988 [5764661481564078896,1288206102755479648,11639588425606172688,3688751436865511841,7305648939978075985,18063813935752368464,12755022151075048733,2834227689642614549,12908229303386300201,1261590096014236469,9391555620698661138,1248540788147966469,12889877322837729825,2383862262958070037,16509651636836217105,6798712632298844705,12875966212244566498,18282032447064765118,5205944886261419392,6901185970273521211,11485786490192308765,17560580267884944881,11592254381628662520,10211950182453593082,12806216097237724968,3315966241172791473,3978709505676607539,8453636038399176711,8194030633299243641,217020712626468635,11877106527136740099,4836412865995540740,9259400914951971651,6917722657679999008,76844748990177405,16364129520424670563,72342234413752326,2402202380058755329,1274829928026702209,16181433944599317937,793108639404654674,6476209738632548832,10537060983752483422,12907918730049336866,1447363580583369526,9404085655208796434,802118038255112550,12889930382931550822,4616189825023996163,4683744923262951488,16169424599717617985,7306352627418202385,2008658266721092965,16167414552027205662,7339571508462034501,7167047159906642053,13161298110276702294,3120219571940124006,1035592567301715012,4661828733032866820,17578467165922922011,4921222591949336819,16433705430299906107,11809751294438368609,12259549823467978756,1041139656831873024,4251433267114319922,2443792695417961279,12339821967124410372,12367916134004630187,229736566187135872,16091765450789105714,4119424094953232304,1991077069871509801,4175447268758225631,3108243708070453162,4557220249774518427,7183306680691711803,16149917094213885984,18611027585966625]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w0,w4,w3,w93,w2,w1],[w71,w0,w4,w78,w3,w2,w1],[w71,w0,w4,w3,w2,w1],[w24,w0,w4,w45,w3,w1],[w0,w202,w4,w3,w2,w1],[w65,w0,w4,w3,w2,w1],[w0,w25,w4,w78,w3,w2,w1],[w24,w0,w79,w4,w3,w2,w1],[w0,w25,w4,w3,w7,w1],[w0,w91,w4,w3,w2,w1],[w0,w4,w123,w3,w2,w1],[w0,w337,w4,w3,w2,w1],[w213,w0,w4,w3,w2,w1],[w0,w103,w4,w3,w2,w1],[w24,w214,w0,w4,w3,w2,w1],[w0,w4,w3,w7,w2,w20,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 153) (nx := s17_x_6) (decHints s17_P 960 [3571655295613940449,6778583838028407602,7089897369870274923,797445100683048555,1006345893262856625,11652608500489943803,7691034474692459067,4264462471284322863,6968822775802802362,2092409450882571,474989293411849,793108639404656648,5107919624910745344,288339090559601438,4661426439588285278,16539620850973084446,7054693547301041074,17334458768802343774,17362467899948986376,16190971656296927069,5899541653038124545,801123825952497677,2317421019974001182,7040958562756993313,12486776091345834598,4261077820961256607,4268111409729024546,822869052486824486,12889877606373417574,12266460197885812592,7640928453201207392,800263093847741798,4262800115413684240,11473665105744605674,4991460923912041910,12803932113409740800,6216193735213936817,7730345344743522917,4765427371260275524,1287998638917940394,2920807687839686177,1304673564135418670,11863644818325484066,4946149905653506338,6163318933588418090,16655005361792953973,10918279755335145218,13194263466247427874,11466924080781265777,6293595016018638262,3571655302022111922,6116220562088015187,1301848258920714769,1232598375108515864,10394943817214809170,8392270386805384944,121627143052959924,12689736383771181057,6076494570546268929,6294150689336960267,5921758870225574229,12835947377862799541,801115051385385136,2491188960687678750,12817959169993945363,1950535287596333728,2315150797430743682,1234287650321147944,840496504493052939,13089055062692508386,4900215692455784723,1006285252786350955,9810622737913707420,13000563595098436674,13375562323250071222,805625028303069736,12836753904218540891,2715871106778206023,4286057223638245855,2475585291980964319,2429827795911873202,6593884691370813467,2282425883]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := [[w0,w4,w3,w2,w20,w1],[w0,w4,w3,w7,w2,w49,w1],[w0,w4,w3,w2,w49,w1],[w32,w0,w4,w3,w7,w2,w1],[w32,w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelN true s17_T 7 s17_d_7_5 := levelStep_fast (nl := 153) (nx := s17_x_6) (decHints s17_P 371 [12878246212101180203,3108200122678255096,12732437767501570603,2900845873973924848,1004628107769031467,13021226699677626381,2159042942359776032,13020105774695314822,2966494643184410804,833932614949712427,2860413168530733304,818297295227522859,2459283439447634799,15050784437397299754,12767488868670119411,801713448995768051,16071984397682848283,1953227124084187200,1806826578041318936,2167088160183621905,17345580176075984975,3320861859084611357,1734362061317251253,12792493481094381851,2500845737404903697,1953191302892388162,12804889911637018696,11692183924867927937,12845359327238446859,3287430975294488800,2468168356686596930,23609332162228368,12718195069002297440,18086458366976072449,13447944493207631471,2356192008358719488,3135947732464196]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := ((s17_d_7_0 ++ (s17_d_7_1 ++ s17_d_7_2)) ++ (s17_d_7_3 ++ (s17_d_7_4 ++ s17_d_7_5)))
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append s17_l_7_0 (LevelN_append s17_l_7_1 s17_l_7_2)) (LevelN_append s17_l_7_3 (LevelN_append s17_l_7_4 s17_l_7_5)))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 89 = s17_d_7.length := by decide +kernel
def s17_d_8 : List (List Nat) := [[w0,w4,w12,w3,w2,w1],[w18,w0,w4,w3,w2,w1],[w13,w0,w4,w3,w2,w1],[w0,w8,w4,w3,w2,w1],[w0,w4,w3,w6,w2,w1],[w21,w0,w4,w3,w2,w1],[w0,w25,w4,w3,w2,w1],[w24,w0,w4,w3,w2,w1],[w0,w4,w3,w7,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 89) (nx := s17_x_7) (decHints s17_P 595 [17369485031090402281,1004754692445383921,15911502212168073615,11205346194079290304,1952767831241207576,13384521780344986604,135087015239480025,137847532616792259,15052704837342804495,4035751951239481395,13517996705583312923,3472338810387500265,18059610067996323888,17488553330780454088,4548655273842242258,11077151604042298047,11469290707575639849,18074585979168525976,17705257961350424614,17705266756621363351,2664162750795120925,914442521820312959,14646537548483761142,17735449175456341930,4559903706821140310,16114354574639357697,463665085283434257,7640924133105035535,3793228214523280228,17825182674318389745,15795548006042931972,17374677484314637779,1535478731629678339,2157746567368736671,6579719614720692578,3598480937416390107,16100964581930228609,10528836604495861793,13841241231323945836,5908095173322017140,2440683401305935040,3172928734972877742,8851622161926588317,17298286968816177018,6258325644548874080,10397200821003915092,12808304451978130015,12330435971039144714,6859246701657579434,16075913316281421300,12689918621501063825,10276935206943448993,12186492694910938942,6879619965645240058,17673237354826374485,9804088458608589744,10511185043826917077,2246882065306299773,16734062556090948464,9804202657921606129,13315087909715786542,17953405901242678216,17503452099952582483,7800508409759800080,4603230510625191695,10024888865722954742,18252845067987262238,17356625633791180301,17415956793396882722,1976659914241313053,136]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_x_8 := toC16 s17_d_8
theorem s17_n_8 : 9 = s17_d_8.length := rfl
def s17_d_9 : List (List Nat) := [[w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 9) (nx := s17_x_8) (decHints s17_P 40 [14522205066247314361,2097724340680858527,8983866637072304317,10151062646306451336,2075]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def s18_T : Nat := 16753540701056174208
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s18_B s15_B s15_L (by decide +kernel)
def s18_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[7,11,29,30],[3,5,6,9,10,13,14,21,22,25,26,28])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [128,2048,536870912,1073741824]
def s18_QM : List Nat := [8,32,64,512,1024,8192,16384,2097152,4194304,33554432,67108864,268435456]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_7 : List (List Nat) := [[w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [110560]) s18_cfg (LevelN_nil true s18_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 18368186892423849984
def s19_R : List Nat := [0,1,2,3,4,5]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19),(5,3,35)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3674993371027341312,4,[0,2,4],false) := mkSlice (w := 40) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (6124895494649937920,4,[1,2,5],false) := mkSlice (w := 24) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (3689292519746568192,4,[0,2,3],false) := mkSlice (w := 48) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (868082074056920076,6,[0,3,4,5],false) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (4919131751843889152,4,[2,3,4],false) := mkSlice (w := 34) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (14757395258967641292,7,[0,2,3,4,5],false) := mkSlice (w := 2) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (1080880403243335680,4,[0,1,4],false) := mkSlice (w := 40) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (6124988951712235520,4,[1,2,4],false) := mkSlice (w := 40) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (3472328296227680304,6,[0,3,4,5],false) := mkSlice (w := 4) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (17361641481138401520,7,[0,1,3,4,5],false) := mkSlice (w := 4) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (71777214294589695,7,[0,1,2,4,5],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SliceProp true s19_R s19_T (1085102592571150095,8,[0,1,3,4,5],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SliceProp true s19_R s19_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_15 : SliceProp true s19_R s19_T (18374966855136706560,7,[0,1,2,4],false) := mkSlice (w := 40) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_16 : SliceProp true s19_R s19_T (281470681808895,7,[0,1,2,3,5],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_17 : SliceProp true s19_R s19_T (280375465082880,4,[0,1,2],false) := mkSlice (w := 40) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_18 : SliceProp true s19_R s19_T (4294967295,8,[0,1,2,3,4],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_19 : SliceProp true s19_R s19_T (71776119061217280,4,[0,1,2],false) := mkSlice (w := 48) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_20 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,2,3,4,5],false) := mkSlice (w := 1) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_21 : SliceProp true s19_R s19_T (18374966859414961920,8,[0,1,2,4,5],false) := mkSlice (w := 8) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_22 : SliceProp true s19_R s19_T (18446744069414584320,10,[0,1,2,3,4],false) := mkSlice (w := 32) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_23 : SliceProp true s19_R s19_T (6148914691236517205,8,[1,2,3,4,5],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_24 : SliceProp true s19_R s19_T (6148914689804861440,7,[1,2,3,4],false) := mkSlice (w := 32) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_25 : SliceProp true s19_R s19_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_26 : SliceProp true s19_R s19_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_27 : SliceProp true s19_R s19_T (18446462598732840960,7,[0,1,2,3],false) := mkSlice (w := 48) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_28 : SliceProp true s19_R s19_T (5787213825698693120,4,[1,3,4],false) := mkSlice (w := 36) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_29 : SliceProp true s19_R s19_T (1085086035219578880,4,[0,1,3],false) := mkSlice (w := 48) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_30 : SliceProp true s19_R s19_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_31 : SliceProp true s19_R s19_T (6148820866244280320,4,[1,2,3],false) := mkSlice (w := 48) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(3674993371027341312,4,[0,2,4],false),(6124895494649937920,4,[1,2,5],false),(572662306,4,[2,3,4],false),(3689292519746568192,4,[0,2,3],false),(868082074056920076,6,[0,3,4,5],false),(4919131751843889152,4,[2,3,4],false),(3689348814741910323,8,[0,2,3,4,5],false),(14757395258967641292,7,[0,2,3,4,5],false),(1080880403243335680,4,[0,1,4],false),(6124988951712235520,4,[1,2,4],false),(3472328296227680304,6,[0,3,4,5],false),(17361641481138401520,7,[0,1,3,4,5],false),(71777214294589695,7,[0,1,2,4,5],false),(1085102592571150095,8,[0,1,3,4,5],false),(65280,4,[0,1,2],false),(18374966855136706560,7,[0,1,2,4],false),(281470681808895,7,[0,1,2,3,5],false),(280375465082880,4,[0,1,2],false),(4294967295,8,[0,1,2,3,4],false),(71776119061217280,4,[0,1,2],false),(12297829382473034410,6,[1,2,3,4,5],false),(18374966859414961920,8,[0,1,2,4,5],false),(18446744069414584320,10,[0,1,2,3,4],false),(6148914691236517205,8,[1,2,3,4,5],false),(6148914689804861440,7,[1,2,3,4],false),(168430090,4,[1,3,4],false),(18446462603027742720,8,[0,1,2,3,5],false),(18446462598732840960,7,[0,1,2,3],false),(5787213825698693120,4,[1,3,4],false),(1085086035219578880,4,[0,1,3],false),(16711680,4,[0,1,2],false),(6148820866244280320,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_31
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(4,[(0,1,2),(1,1,2)]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[(1,0,1),(0,5,3)]),(10,[(0,1,2),(1,1,2)]),(11,[(0,2,3),(1,2,3)]),(13,[]),(14,[]),(12,[]),(15,[]),(16,[(0,1,2),(1,1,2)]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(12,[(0,1,2),(1,1,2)]),(4,[(1,1,2)]),(4,[(0,1,2)]),(12,[(1,1,2),(0,5,3)]),(15,[(1,1,2)]),(15,[(1,1,2),(2,4,3)]),(23,[]),(24,[]),(25,[]),(11,[(2,2,3)]),(26,[]),(16,[]),(27,[]),(12,[(0,0,1),(1,5,2)]),(16,[(0,0,1),(1,5,2)]),(10,[(2,1,2)]),(11,[(0,2,3)]),(11,[(1,2,3)]),(28,[]),(4,[(3,1,2)]),(6,[(0,2,3)]),(16,[(1,0,1),(0,5,3)]),(4,[(2,1,2)]),(29,[]),(26,[(1,1,2),(1,5,0)]),(7,[(3,2,3)]),(30,[]),(26,[(1,0,2),(1,1,2)]),(10,[(1,1,2)]),(21,[(1,0,2),(1,1,2)]),(21,[(1,1,2),(2,5,0)]),(26,[(1,0,1),(2,5,2)]),(21,[(1,1,2),(1,5,0)]),(21,[(1,0,1)]),(26,[(1,0,1)]),(12,[(1,0,1)]),(16,[(1,0,1)]),(15,[(1,0,1)]),(6,[(0,0,3),(3,5,2)]),(12,[(1,1,2),(2,5,0)]),(16,[(1,1,2),(2,5,0)]),(6,[(0,0,2)]),(16,[(0,1,2)]),(4,[(0,0,2)]),(4,[(0,0,1)]),(4,[(1,0,1)]),(16,[(1,1,2)]),(31,[]),(6,[(0,0,3)]),(12,[(1,1,2),(0,5,0)]),(4,[(3,0,1)]),(16,[(1,1,2),(0,5,0)]),(4,[(3,2,3)]),(12,[(1,1,2)]),(10,[(3,1,2)]),(26,[(1,1,2),(2,5,0)]),(15,[(1,1,2),(2,4,0)]),(7,[(3,2,3),(3,5,4)]),(21,[(1,1,2)]),(26,[(1,1,2)]),(10,[(0,1,2)]),(27,[(1,1,2)]),(18,[(1,1,2)]),(12,[(2,1,2)]),(13,[(0,2,3)]),(24,[(0,2,3)]),(23,[(0,1,2)]),(24,[(0,1,2)]),(23,[(0,0,2)]),(12,[(1,0,2)]),(16,[(1,0,2)]),(21,[(1,0,1),(2,5,2)]),(12,[(3,0,1)]),(26,[(1,0,2)]),(12,[(3,0,2)]),(10,[(0,0,2)]),(24,[(0,2,3),(3,4,0)]),(6,[(0,2,3),(3,5,0)]),(21,[(1,0,2)]),(16,[(3,0,1)]),(12,[(0,1,2)]),(23,[(0,0,1)]),(16,[(2,1,2)]),(23,[(0,0,1),(3,5,2)]),(22,[(0,1,2),(1,1,2)]),(22,[(0,1,2),(1,5,0)]),(27,[(1,1,2),(2,4,0)]),(16,[(1,1,2),(0,5,3)]),(22,[(1,1,2),(2,5,0)]),(22,[(1,0,1),(0,5,3)]),(22,[(3,2,3),(1,5,0)]),(22,[(0,3,4),(1,0,1)]),(27,[(1,0,1)]),(22,[(0,3,4),(1,0,2)]),(22,[(3,1,3),(1,5,0)]),(22,[(3,0,1),(0,3,4)]),(22,[(0,1,2)]),(22,[(1,1,2),(3,0,3)]),(22,[(1,1,2)]),(22,[(2,1,2)]),(23,[(0,0,3)]),(13,[(0,0,2)]),(22,[(3,2,3),(3,0,4)]),(22,[(0,3,4),(1,5,0)]),(22,[(3,0,4),(3,5,3)]),(22,[(3,0,3),(3,1,4)]),(10,[(3,0,2)]),(22,[(0,1,2),(0,3,4)]),(22,[(1,1,2),(0,5,3)]),(22,[(1,1,2),(0,3,4)]),(22,[(2,1,2),(0,3,4)]),(22,[(0,2,3),(1,5,1)]),(22,[(0,2,4),(3,5,3)]),(23,[(0,1,3)]),(22,[(3,2,3),(1,5,1)]),(22,[(1,0,1)]),(22,[(1,0,2)]),(22,[(3,0,1)]),(22,[(3,0,3)]),(22,[(0,1,3)]),(22,[(3,1,3)]),(22,[(3,2,3)]),(22,[(0,3,4)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[3],[1],[1,3]],[11,13,14,15,19,21,22,23,25,27,29,30,35,37,39,43,45,46,51,53,54,57,58,60],[3,5,6,7,9,10,12,16,17,18,20,24,26,28,33,34,36,38,40,41,42,44,49,50,52,56])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2048,8192,16384,32768,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,34359738368,137438953472,549755813888,8796093022208,35184372088832,70368744177664,2251799813685248,9007199254740992,18014398509481984,144115188075855872,288230376151711744,1152921504606846976]
def s19_QM : List Nat := [8,32,64,128,512,1024,4096,65536,131072,262144,1048576,16777216,67108864,268435456,8589934592,17179869184,68719476736,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,562949953421312,1125899906842624,4503599627370496,72057594037927936]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 150 150 67108863 24 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,18014398777917444,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,288230380446679104]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[2,1,5,4,7,18,0,24,33,35,12,6,25,11,45,3],[37,34,16,38,17,19,22,9,53,29,26,39,10,49,28,47],[50,86,8,85,74,60,80,31,27,43,91,36,61,62,57,44],[15,73,21,82,51,68,87,88,54,23,20,92,108,58,107,42],[66,89,90,52,125,64,111,151,99,169,159,160,174,175,55,123],[126,152,164,14,187,186,171,173,181,201,207,150,179,162,163,167],[170,172,178,13,197,202,214,232,30,157,161,176,184,227,228,231],[233,243,246,247,59,95,155,158,168,177,278,294,183,300,301,200],[210,196,221,206,230,236,240,244,245,249,260,63,352,154,166,381],[275,280,295,188,304,191,193,194,195,203,204,198,180,215,216,217],[218,220,225,226,229,234,241,242,250,254,256,261,189,288,347,348],[353,357,383,385,96,145,153,156,185,192,308,199,205,208,279,211],[212,219,222,223,235,237,239,251,253,379,40,56,302,307,314,323],[327,329,330,332,335,337,342,354,356,112,149,165,380,269,272,276],[298,313,209,182,345,255,257,259,262,264,46,65,69,76,450,451],[281,290,296,324,325,338,341,360,365,384,386,387,98,109,136,142],[270,271,273,277,297,190,311,306,303,213,224]]
def s19_d_3 : List (List Nat) := [[w34,w6,w53,w5],[w0,w124,w11,w7],[w34,w6,w7,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 3 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w38,w9,w6,w36,w1],[w9,w6,w53,w10,w5],[w16,w34,w6,w7,w5],[w16,w9,w22,w7,w5],[w15,w34,w6,w7,w5],[w0,w23,w11,w2,w215],[w149,w0,w23,w11,w1],[w0,w23,w14,w338,w5],[w0,w23,w11,w216,w1],[w217,w0,w23,w11,w2],[w0,w23,w11,w7,w10],[w0,w124,w11,w2,w1],[w218,w0,w11,w2,w1],[w0,w124,w6,w7,w5],[w0,w23,w22,w7,w5],[w0,w219,w6,w7,w5],[w0,w34,w11,w6,w7],[w0,w9,w22,w11,w7],[w34,w6,w7,w20,w5],[w9,w6,w7,w41,w10],[w43,w34,w6,w7,w5],[w220,w0,w6,w7,w5],[w125,w0,w34,w6,w7],[w4,w34,w3,w7,w41],[w0,w8,w11,w53,w10],[w105,w0,w8,w11,w7],[w106,w0,w22,w11,w7],[w339,w55,w2,w1,w5],[w0,w221,w6,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 3) (nx := s19_x_3) (decHints s19_P 6 [1036376484949979183]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 29 = s19_d_4.length := rfl
def s19_d_5_0 : List (List Nat) := [[w0,w46,w17,w6,w7,w5],[w126,w0,w46,w6,w7,w5],[w340,w0,w4,w3,w150,w5],[w341,w0,w85,w2,w1,w5],[w342,w0,w4,w3,w2,w5],[w9,w14,w80,w2,w1,w5],[w38,w9,w6,w28,w1,w5],[w151,w9,w6,w2,w1,w5],[w9,w14,w6,w2,w1,w74],[w30,w9,w6,w2,w36,w1],[w38,w0,w8,w47,w1,w5],[w343,w0,w80,w2,w1,w5],[w38,w0,w8,w6,w36,w1],[w344,w0,w4,w3,w2,w5],[w39,w222,w9,w6,w2,w5],[w16,w29,w8,w14,w1,w5],[w152,w0,w8,w6,w2,w1],[w15,w152,w4,w3,w2,w1],[w38,w13,w16,w8,w1,w5],[w345,w0,w6,w2,w1,w5],[w9,w6,w2,w53,w1,w5],[w16,w9,w6,w7,w10,w5],[w16,w34,w6,w2,w1,w5],[w16,w9,w22,w2,w1,w5],[w153,w9,w6,w2,w1,w5],[w27,w15,w9,w2,w1,w5],[w15,w9,w6,w7,w10,w5],[w15,w34,w6,w2,w1,w5],[w9,w6,w2,w154,w1,w5],[w149,w0,w9,w6,w1,w5],[w223,w0,w23,w2,w1,w5],[w0,w23,w40,w14,w1,w5],[w0,w23,w224,w2,w1,w5],[w81,w0,w23,w26,w2,w5],[w0,w23,w6,w2,w215,w5],[w149,w0,w23,w6,w1,w5],[w0,w155,w23,w11,w2,w1],[w0,w23,w14,w156,w1,w5],[w0,w23,w11,w2,w156,w1],[w0,w23,w6,w216,w1,w5],[w217,w0,w23,w6,w2,w5],[w225,w0,w23,w11,w2,w1],[w127,w0,w23,w14,w1,w5],[w127,w0,w23,w11,w2,w1],[w23,w14,w57,w2,w1,w5],[w0,w23,w72,w2,w1,w5],[w38,w0,w23,w2,w1,w5],[w0,w23,w14,w7,w1,w5],[w19,w0,w23,w26,w2,w5],[w0,w23,w11,w7,w2,w1],[w0,w23,w11,w2,w1,w10],[w19,w0,w23,w11,w2,w1],[w0,w23,w6,w7,w10,w5],[w0,w124,w6,w2,w1,w5],[w218,w0,w6,w2,w1,w5],[w0,w23,w22,w2,w1,w5],[w0,w23,w67,w2,w1,w5],[w90,w0,w6,w7,w10,w5],[w0,w219,w6,w2,w1,w5],[w346,w0,w9,w2,w1,w5],[w0,w40,w86,w6,w7,w5],[w0,w347,w9,w6,w2,w1],[w9,w14,w6,w157,w2,w1],[w27,w0,w9,w11,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0 : LevelN true s19_T 5 s19_d_5_0 := levelStep_fast (nl := 29) (nx := s19_x_4) (decHints s19_P 64 [212002656681766934,2250532497619094543,4553141830953959174,17570788719246690299,18023389186519729122,2521786001753313219,141616216923045919,17325895526003977995,100708106]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_1 : List (List Nat) := [[w0,w9,w11,w6,w7,w10],[w0,w34,w11,w6,w2,w1],[w0,w9,w22,w11,w2,w1],[w9,w6,w7,w20,w10,w5],[w9,w6,w7,w2,w41,w1],[w43,w9,w6,w7,w10,w5],[w0,w34,w9,w6,w7,w5],[w0,w34,w6,w7,w5],[w0,w9,w22,w6,w7,w5],[w31,w0,w9,w6,w7,w5],[w220,w0,w6,w2,w1,w5],[w125,w0,w34,w6,w2,w1],[w4,w34,w3,w7,w20,w5],[w4,w9,w3,w7,w41,w10],[w43,w4,w34,w3,w7,w5],[w125,w0,w4,w34,w3,w7],[w0,w8,w14,w53,w1,w5],[w0,w8,w11,w2,w53,w1],[w16,w0,w8,w11,w7,w10],[w128,w0,w8,w11,w2,w1],[w95,w16,w0,w11,w2,w1],[w0,w8,w6,w53,w10,w5],[w16,w0,w8,w22,w7,w5],[w31,w33,w0,w6,w7,w5],[w27,w0,w8,w11,w7,w10],[w0,w8,w22,w11,w7],[w31,w0,w8,w11,w6,w7],[w106,w0,w22,w11,w2,w1],[w348,w8,w55,w2,w1,w5],[w0,w8,w55,w7,w10,w5],[w0,w8,w6,w7,w41,w10],[w0,w129,w6,w7,w10,w5],[w105,w0,w8,w6,w7,w5],[w27,w0,w8,w22,w7,w5],[w106,w0,w22,w6,w7,w5],[w0,w8,w226,w6,w7,w5],[w31,w0,w8,w6,w7,w107],[w0,w221,w4,w3,w7,w5],[w0,w4,w3,w11,w53,w10],[w0,w4,w3,w22,w53,w5],[w105,w0,w4,w3,w11,w7],[w0,w4,w3,w22,w7,w41],[w227,w0,w4,w3,w7,w10],[w0,w4,w3,w22,w349,w5],[w228,w0,w4,w3,w22,w7],[w350,w0,w4,w3,w22,w5],[w0,w4,w3,w22,w229,w7],[w0,w4,w3,w22,w7,w351],[w352,w31,w0,w4,w3,w7],[w353,w4,w3,w2,w1,w5],[w354,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1 : LevelN true s19_T 5 s19_d_5_1 := levelStep_fast (nl := 29) (nx := s19_x_4) (decHints s19_P 73 [3890880504248266783,16212413111589663474,3446364631347914031,3888347465412441701,12822926205488445430,13978627619256492784,2234332006746092847,8210378509230482161,7350989926946700159,1145022884225359740,2266137717540614910,1122801]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5 : List (List Nat) := (s19_d_5_0 ++ s19_d_5_1)
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := (LevelN_append s19_l_5_0 s19_l_5_1)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 115 = s19_d_5.length := by decide +kernel
def s19_d_6_0 : List (List Nat) := [[w0,w4,w230,w3,w7,w5],[w0,w4,w231,w48,w7,w5],[w0,w12,w17,w6,w7,w10,w5],[w0,w46,w17,w6,w2,w1,w5],[w0,w4,w3,w355,w2,w1,w5],[w0,w4,w46,w3,w17,w7,w5],[w0,w4,w232,w6,w7,w5],[w31,w0,w4,w17,w6,w7,w5],[w126,w0,w46,w6,w2,w1,w5],[w21,w0,w46,w3,w7,w5],[w31,w21,w0,w12,w3,w7,w5],[w0,w4,w3,w150,w7,w5],[w31,w0,w4,w3,w59,w7,w5],[w31,w37,w0,w4,w3,w7,w5],[w0,w4,w46,w3,w233,w7,w5],[w126,w0,w4,w46,w3,w7,w5],[w0,w4,w356,w12,w3,w7,w5],[w18,w0,w51,w3,w7,w10,w5],[w31,w0,w4,w51,w3,w7,w5],[w18,w52,w0,w6,w7,w10,w5],[w31,w18,w0,w3,w6,w7,w5],[w0,w158,w130,w6,w2,w1,w5],[w0,w85,w6,w2,w1,w234,w5],[w159,w0,w85,w6,w2,w1,w5],[w235,w0,w130,w6,w2,w1,w5],[w0,w4,w158,w3,w357,w1,w5],[w159,w358,w0,w4,w3,w2,w5],[w9,w47,w6,w2,w1,w5],[w9,w14,w6,w2,w1,w63,w5],[w30,w9,w6,w2,w28,w1,w5],[w9,w6,w2,w36,w1],[w33,w0,w6,w68,w2,w1,w5],[w33,w0,w6,w2,w36,w1],[w0,w8,w14,w80,w2,w1,w5],[w30,w0,w8,w47,w2,w1,w5],[w0,w8,w160,w80,w2,w1,w5],[w0,w8,w47,w2,w1,w236,w5],[w161,w0,w8,w47,w2,w1,w5],[w237,w0,w8,w80,w2,w1,w5],[w38,w0,w8,w6,w28,w1,w5],[w151,w0,w8,w6,w2,w1,w5],[w0,w8,w14,w6,w2,w1,w74],[w0,w8,w6,w2,w238,w1,w5],[w30,w0,w8,w6,w2,w131,w5],[w30,w0,w8,w6,w2,w36,w1],[w162,w0,w8,w6,w2,w1,w5],[w38,w0,w4,w3,w47,w1,w5],[w0,w4,w3,w160,w359,w1,w5],[w161,w360,w0,w4,w3,w2,w5],[w38,w0,w4,w3,w6,w36,w1],[w162,w0,w4,w3,w11,w2,w1],[w39,w40,w9,w6,w2,w1,w5],[w39,w239,w9,w6,w2,w1,w5],[w39,w222,w4,w9,w3,w2,w5],[w44,w140,w0,w4,w3,w2,w1],[w240,w0,w8,w6,w2,w1,w5],[w16,w29,w8,w6,w2,w1,w5],[w33,w29,w0,w6,w2,w1,w5],[w30,w0,w108,w8,w6,w2,w5],[w44,w29,w0,w8,w6,w2,w1],[w16,w29,w4,w3,w11,w2,w1],[w30,w15,w108,w4,w3,w2,w5],[w44,w15,w29,w4,w3,w2,w1],[w152,w0,w4,w3,w6,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0 : LevelN true s19_T 6 s19_d_6_0 := levelStep_fast (nl := 115) (nx := s19_x_5) (decHints s19_P 201 [4472568940110590433,17366708515259015526,3423567635576924954,6708145845737782368,1615873849201653201,14272400864179508689,12779440126209540375,2451754528463321785,17487301444054548959,1324577105916709,490693485852058114,17631675846185186223,440792435070591216,16149452929287268303,6193018344426913574,18194263357711380482,14937248085586358017,3674725755943587656,2819054777778418223,17302841802975307296,4823860633788228149,30331743]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1 : List (List Nat) := [[w96,w0,w8,w14,w2,w1,w5],[w13,w16,w8,w14,w2,w1,w5],[w13,w16,w8,w26,w2,w1,w5],[w0,w8,w6,w163,w2,w1,w5],[w164,w0,w8,w6,w2,w1,w5],[w15,w4,w3,w163,w2,w1,w5],[w15,w164,w4,w3,w2,w1,w5],[w16,w40,w9,w6,w2,w1,w5],[w81,w16,w9,w6,w2,w1,w5],[w16,w9,w6,w7,w2,w1,w5],[w16,w9,w6,w2,w1,w10,w5],[w19,w16,w9,w6,w2,w1,w5],[w15,w9,w6,w7,w2,w1,w5],[w15,w9,w6,w2,w1,w10,w5],[w19,w15,w9,w6,w2,w1,w5],[w132,w9,w6,w7,w2,w1,w5],[w133,w9,w6,w7,w2,w1,w5],[w0,w155,w9,w6,w2,w1,w5],[w127,w0,w9,w6,w2,w1,w5],[w0,w23,w40,w6,w2,w1,w5],[w81,w0,w23,w6,w2,w1,w5],[w0,w23,w9,w14,w2,w1,w5],[w0,w155,w23,w6,w2,w1,w5],[w0,w23,w6,w2,w156,w1,w5],[w225,w0,w23,w6,w2,w1,w5],[w127,w0,w23,w6,w2,w1,w5],[w0,w23,w14,w2,w1,w5],[w0,w23,w11,w2,w1],[w0,w23,w6,w7,w2,w1,w5],[w0,w23,w6,w2,w1,w10,w5],[w19,w0,w23,w6,w2,w1,w5],[w90,w0,w6,w7,w2,w1,w5],[w90,w0,w6,w2,w1,w10,w5],[w19,w90,w0,w6,w2,w1,w5],[w223,w0,w9,w6,w2,w1,w5],[w0,w241,w9,w6,w2,w1,w5],[w242,w0,w9,w6,w2,w1,w5],[w0,w40,w9,w6,w2,w1,w243],[w0,w40,w86,w6,w2,w1,w5],[w0,w40,w9,w14,w6,w1,w5],[w30,w0,w86,w9,w6,w2,w5],[w44,w0,w40,w9,w6,w2,w1],[w0,w40,w9,w6,w7,w1,w5],[w19,w0,w86,w9,w6,w2,w5],[w0,w9,w224,w6,w2,w1,w5],[w0,w9,w6,w244,w2,w1,w5],[w81,w0,w9,w26,w6,w2,w5],[w81,w0,w9,w6,w7,w2,w5],[w9,w14,w6,w57,w2,w1,w5],[w361,w0,w9,w6,w2,w1,w5],[w0,w9,w72,w6,w2,w1,w5],[w38,w0,w9,w6,w2,w1,w5],[w0,w9,w14,w6,w7,w1,w5],[w19,w0,w9,w26,w6,w2,w5],[w0,w362,w9,w6,w2,w1,w5],[w0,w9,w6,w134,w2,w1,w5],[w30,w0,w9,w6,w7,w2,w5],[w0,w9,w11,w6,w7,w2,w1],[w0,w9,w11,w6,w2,w1,w10],[w19,w0,w9,w11,w6,w2,w1],[w44,w0,w9,w6,w7,w2,w1],[w9,w6,w7,w2,w20,w1,w5],[w43,w9,w6,w7,w2,w1,w5],[w112,w0,w9,w6,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1 : LevelN true s19_T 6 s19_d_6_1 := levelStep_fast (nl := 115) (nx := s19_x_5) (decHints s19_P 287 [2369158099600011296,12822402300007949859,12822805802250298550,284324018134327583,8282155037603282690,12829453654689860448,6859826877264168180,94466685508120615,8498914476059263008,10515969034764480831,11309113500971327280,3197286766997604959,15416734667049533984,16149405441509559247,3817750443071611389,17334176911431433679,3403982184988417860,18329548162504793593,17519181720655597557,1089838057617757213,17438837166832743055,4103342380930960150,945527383574831136,382606956758714610,438239092727034416,15416385240439073887,12939671194935689760,171699882007392820,4968045639409797362,17303405015665148527,7561639382191841505,178]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_2 : List (List Nat) := [[w27,w0,w9,w6,w2,w1,w5],[w0,w9,w6,w7,w10,w5],[w0,w34,w9,w6,w2,w1,w5],[w0,w34,w6,w2,w1,w5],[w0,w9,w22,w6,w2,w1,w5],[w0,w245,w9,w6,w2,w1,w5],[w0,w9,w67,w6,w2,w1,w5],[w0,w4,w40,w86,w3,w7,w5],[w4,w9,w3,w7,w20,w10,w5],[w4,w9,w3,w7,w2,w41,w1],[w43,w4,w9,w3,w7,w10,w5],[w4,w9,w3,w2,w154,w1,w5],[w0,w4,w34,w9,w3,w7,w5],[w0,w4,w34,w3,w7,w5],[w31,w0,w4,w9,w3,w7,w5],[w125,w0,w4,w34,w3,w2,w1],[w97,w0,w8,w6,w1,w10,w5],[w16,w8,w14,w57,w2,w1,w5],[w16,w0,w8,w72,w2,w1,w5],[w38,w16,w0,w8,w2,w1,w5],[w16,w0,w8,w14,w7,w1,w5],[w19,w16,w0,w8,w26,w2,w5],[w16,w0,w8,w11,w7,w2,w1],[w16,w0,w8,w11,w2,w1,w10],[w19,w16,w0,w8,w11,w2,w1],[w0,w8,w6,w2,w53,w1,w5],[w16,w0,w8,w6,w7,w10,w5],[w128,w0,w8,w6,w2,w1,w5],[w95,w16,w0,w6,w2,w1,w5],[w16,w0,w8,w22,w2,w1,w5],[w153,w0,w8,w6,w2,w1,w5],[w16,w0,w8,w67,w2,w1,w5],[w27,w15,w0,w8,w2,w1,w5],[w15,w0,w8,w6,w7,w10,w5],[w95,w15,w0,w6,w2,w1,w5],[w33,w0,w6,w7,w10,w5],[w106,w0,w6,w2,w1,w5],[w33,w0,w6,w2,w50,w1],[w33,w0,w6,w363,w2,w1,w5],[w0,w8,w14,w6,w157,w2,w1],[w364,w0,w26,w6,w2,w1,w5],[w0,w8,w14,w246,w6,w2,w1],[w135,w247,w0,w8,w6,w2,w5],[w0,w8,w365,w6,w2,w1,w5],[w0,w8,w6,w7,w248,w2,w5],[w27,w0,w8,w11,w7,w2,w1],[w27,w0,w8,w11,w2,w1],[w0,w8,w11,w6,w7,w10],[w95,w0,w11,w6,w2,w1],[w0,w8,w22,w11,w2,w1],[w0,w8,w55,w7,w2,w1,w5],[w0,w8,w6,w7,w20,w10,w5],[w0,w8,w6,w7,w2,w41,w1],[w0,w129,w6,w7,w2,w1,w5],[w43,w0,w8,w6,w7,w10,w5],[w0,w366,w6,w7,w2,w1,w5],[w0,w8,w6,w2,w154,w1,w5],[w27,w0,w8,w6,w7,w10,w5],[w27,w0,w8,w11,w2,w1,w5],[w0,w8,w22,w6,w7,w5],[w31,w0,w8,w6,w7,w5],[w106,w0,w22,w6,w2,w1,w5],[w0,w8,w249,w67,w6,w2,w1],[w142,w0,w4,w3,w7,w10,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_2 : LevelN true s19_T 6 s19_d_6_2 := levelStep_fast (nl := 115) (nx := s19_x_5) (decHints s19_P 317 [286857528190574338,18383591363786110063,7723505751560615526,13117691521196058767,5425543305371781984,7093018741310381926,16572154952834938038,17303026000907409648,17674085875265773700,4569168175822946182,17901639311698653939,17731065860576405043,8031871948587381142,17748405575425064393,644136941032910803,6048973099423114303,16280550088678765314,10323369301034091823,18095424377328955913,6873970731789332388,18036848269597503247,18383520089770577681,7476510783329796099,16168985202921109116,2516964584982941538,17776550774657182699,16203806591773211842,6919416847960860622,2753659130642130492,17633318905062581858,4559602423411205816,15347228865097693126,7439673009604881743,5721699231783057471,13971991684123158474,7750527593484153847,9871168443994043382,18117806163771428710,90345229]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_3 : List (List Nat) := [[w0,w8,w4,w3,w7,w41,w10],[w0,w129,w4,w3,w7,w10,w5],[w31,w0,w8,w4,w3,w7,w107],[w97,w0,w4,w3,w22,w1,w5],[w0,w4,w3,w14,w53,w1,w5],[w0,w4,w3,w11,w2,w53,w1],[w16,w0,w4,w3,w11,w7,w10],[w128,w0,w4,w3,w11,w2,w1],[w0,w4,w3,w6,w53,w10,w5],[w16,w0,w4,w3,w22,w7,w5],[w15,w0,w4,w3,w11,w7,w10],[w15,w0,w4,w3,w22,w7,w5],[w31,w15,w0,w4,w3,w7,w5],[w0,w4,w3,w367,w2,w1],[w27,w0,w4,w3,w11,w7,w10],[w0,w4,w3,w22,w11,w7],[w31,w0,w4,w3,w11,w6,w7],[w0,w4,w3,w55,w7,w10,w5],[w0,w4,w3,w22,w7,w20,w5],[w0,w4,w3,w6,w7,w41,w10],[w227,w0,w4,w3,w7,w2,w1],[w44,w0,w4,w3,w55,w2,w1],[w368,w0,w4,w3,w55,w2,w1],[w0,w4,w3,w6,w2,w369,w1],[w0,w4,w3,w250,w7,w10,w5],[w43,w0,w4,w3,w22,w7,w5],[w105,w0,w4,w3,w6,w7,w5],[w27,w0,w4,w3,w22,w7,w5],[w165,w0,w4,w3,w22,w7,w5],[w0,w4,w3,w22,w166,w7,w5],[w167,w0,w4,w3,w22,w7,w5],[w168,w0,w4,w3,w22,w7,w5],[w0,w4,w3,w22,w7,w370,w5],[w105,w0,w4,w3,w22,w7,w5],[w0,w4,w3,w226,w6,w7,w5],[w31,w0,w4,w3,w6,w7,w107],[w228,w0,w4,w3,w22,w2,w1],[w165,w4,w3,w166,w2,w1,w5],[w0,w4,w3,w22,w229,w2,w1],[w167,w168,w4,w3,w2,w1,w5],[w31,w0,w73,w4,w3,w7,w5],[w21,w0,w4,w3,w7,w41,w10],[w31,w21,w0,w4,w3,w7,w107],[w251,w4,w3,w114,w2,w1,w5],[w252,w371,w4,w3,w2,w1,w5],[w0,w4,w372,w3,w7,w5],[w0,w4,w373,w3,w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_3 : LevelN true s19_T 6 s19_d_6_3 := levelStep_fast (nl := 115) (nx := s19_x_5) (decHints s19_P 136 [2002120260717711935,17589177012605877583,1006215656916564803,17982684171598797775,15633906481056575960,16099928472185982255,18209878884373483232,8033415461918783160,12782335849809045246,11212586824686836409,12735049409355251567,16133854567657615371,14656625342322249760,7477699544362449839,17732860813308296285,8042047783360065799,8078879396437096893,12675655691719802703,404125892894]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6 : List (List Nat) := ((s19_d_6_0 ++ s19_d_6_1) ++ (s19_d_6_2 ++ s19_d_6_3))
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := (LevelN_append (LevelN_append s19_l_6_0 s19_l_6_1) (LevelN_append s19_l_6_2 s19_l_6_3))
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 239 = s19_d_6.length := by decide +kernel
def s19_d_7_0 : List (List Nat) := [[w65,w0,w4,w48,w2,w1,w5],[w0,w4,w69,w3,w7,w10,w5],[w0,w4,w230,w3,w2,w1,w5],[w0,w4,w69,w3,w2,w50,w1],[w0,w4,w374,w48,w2,w1,w5],[w253,w0,w4,w254,w48,w2,w1,w5],[w253,w0,w4,w48,w2,w1,w5],[w0,w4,w255,w48,w7,w1,w5],[w19,w0,w4,w254,w48,w2,w5],[w0,w4,w48,w7,w10,w5],[w169,w0,w69,w2,w1,w5],[w0,w4,w231,w48,w2,w1,w5],[w0,w4,w375,w48,w2,w1,w5],[w0,w4,w48,w2,w50,w1],[w83,w0,w3,w7,w10,w5],[w83,w0,w3,w2,w50,w1],[w0,w4,w376,w377,w3,w2,w1,w5],[w378,w0,w4,w3,w379,w2,w1,w5],[w0,w4,w3,w256,w10,w5],[w0,w12,w17,w6,w7,w2,w1,w5],[w0,w12,w17,w6,w2,w1,w10,w5],[w19,w0,w12,w17,w6,w2,w1,w5],[w0,w4,w35,w3,w170,w2,w1,w5],[w19,w0,w4,w61,w3,w17,w2,w5],[w0,w4,w12,w3,w17,w7,w10,w5],[w0,w4,w46,w3,w17,w2,w1,w5],[w0,w4,w171,w3,w17,w2,w1,w5],[w0,w4,w35,w3,w131,w1,w5],[w0,w4,w35,w3,w36,w1],[w0,w4,w17,w6,w7,w10,w5],[w0,w4,w232,w6,w2,w1,w5],[w21,w0,w12,w3,w7,w10,w5],[w21,w0,w46,w3,w2,w1,w5],[w15,w0,w4,w3,w7,w2,w1,w5],[w0,w4,w3,w59,w7,w10,w5],[w0,w4,w3,w150,w2,w1,w5],[w37,w0,w4,w3,w7,w10,w5],[w0,w4,w35,w61,w3,w2,w257,w5],[w121,w0,w4,w3,w116,w170,w1,w5],[w0,w4,w35,w61,w3,w7,w5],[w0,w4,w35,w3,w50,w1],[w0,w4,w380,w381,w3,w2,w1,w5],[w382,w0,w4,w3,w383,w2,w1,w5],[w62,w0,w4,w384,w3,w2,w1,w5],[w62,w385,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelN true s19_T 7 s19_d_7_0 := levelStep_fast (nl := 239) (nx := s19_x_6) (decHints s19_P 753 [3682432714801905672,3718164624415170842,16221626787729314061,14200233038653284805,12808548618293227287,1948792792571562682,2026088479230900248,4733763123902380828,1277891977886938548,74600805470113839,1274994911946550785,10019397065281088443,10309074567573288977,17411205016099720991,3678174294976623096,12727482744772927755,17370679810348615350,17938366875111186936,18310128456373674266,17501302734661477902,3110736175082627520,4277885161755894448,1406109439684108574,12254753178574860465,2025526988280367633,12901467371207397137,13164050992298856752,2162256776391811334,7052951484859548129,2019580835677987102,2162265563895226654,1347453706934551017,6908892481144419099,2044090942291517024,7057476056290943262,3132022579968022048,9358287699995395615,12755053899749755737,8963886590659939081,16076513437715684811,839424812943874418,13596572231129579467,4445371691735405853,11376095950562359699,16797878714497097758,15117400333239655937,15905787916401925397,15888661403516935645,16354212770617564637,15094794030597464029,3310340009483783444,15032819076018457543,8964351363343304701,7417699602134689297,12731873810418065439,2698314161746306999,8970080776867795927,13776402942411653461,13382929845142534609,8691141311869925322,4368977739755297656,6576447608846228292,10663327372938599325,1252394432601206685,1953191100325418950,16700994189193228815,3672078299667953105,10041367205169025551,12412225051510116747,4702114338978245661,2139737719869268019,12876668753137241521,13167312900036996913,15112704567205608383,24338]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := [[w0,w4,w46,w12,w3,w7,w5],[w0,w4,w46,w3,w7,w5],[w31,w0,w4,w12,w3,w7,w5],[w0,w4,w46,w3,w233,w2,w1,w5],[w126,w0,w4,w46,w3,w2,w1,w5],[w0,w4,w109,w3,w7,w10,w5],[w18,w0,w51,w3,w7,w2,w1,w5],[w18,w0,w51,w3,w2,w1,w10,w5],[w19,w18,w0,w51,w3,w2,w1,w5],[w0,w4,w51,w3,w7,w10,w5],[w0,w94,w386,w4,w3,w2,w1,w5],[w18,w52,w0,w6,w7,w2,w1,w5],[w18,w52,w0,w6,w2,w1,w10,w5],[w19,w18,w52,w0,w6,w2,w1,w5],[w18,w52,w0,w4,w3,w7,w10,w5],[w18,w0,w3,w6,w7,w10,w5],[w31,w18,w0,w4,w3,w7,w5],[w87,w0,w8,w6,w2,w1,w5],[w15,w87,w4,w3,w2,w1,w5],[w82,w0,w8,w6,w2,w1],[w0,w85,w6,w2,w1,w5],[w0,w4,w158,w130,w3,w2,w1,w5],[w0,w4,w85,w3,w2,w1,w234,w5],[w159,w0,w4,w85,w3,w2,w1,w5],[w235,w0,w4,w130,w3,w2,w1,w5],[w0,w4,w3,w387,w2,w1,w5],[w0,w4,w3,w388,w2,w1],[w0,w389,w4,w3,w390,w2,w1,w5],[w391,w0,w4,w3,w392,w2,w1,w5],[w29,w0,w4,w3,w36,w1],[w9,w6,w2,w28,w1,w5],[w4,w9,w3,w2,w36,w1],[w33,w0,w6,w2,w28,w1,w5],[w0,w8,w47,w6,w2,w1,w5],[w0,w8,w47,w2,w1,w5],[w0,w8,w14,w6,w2,w1,w63,w5],[w30,w0,w8,w6,w2,w28,w1,w5],[w0,w8,w6,w68,w2,w1,w5],[w0,w8,w6,w2,w36,w1],[w0,w4,w3,w258,w47,w6,w2,w1],[w0,w4,w3,w14,w80,w2,w1,w5],[w30,w0,w4,w3,w47,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelN true s19_T 7 s19_d_7_1 := levelStep_fast (nl := 239) (nx := s19_x_6) (decHints s19_P 793 [2168421377636720993,9435349284971876635,1273412177587456527,3321336228802046998,3312333830163120412,7507252185784186535,17852461826919767068,17420427001615999362,13963990649680703392,3887979889140146417,18118789516606366107,1570404910834061569,14391882198513589073,4371939137695071251,18002595786822389935,12808548618349925920,2500675387828325050,4402780196285981743,2002783610307952331,13636842134883257115,7930578369890306908,6927114634473976363,4826932474339353558,9364895806614069494,17370918202207903590,1611750262224057985,7282704010936448529,2384184248150436779,4909117928419406336,13780487240207958562,3449128265266020128,4268042966941713438,12673176493854946575,18251765466427416608,153157717916257026,7697744875336368678,2160636431202115328,15853200686805295321,153124723828485574,2445491702037855007,13116933744812319477,17659161353175941624,1964046498213198109,4909965630672843300,18139245148658944040,2314887458113436667,144150509920460832,10584024281920963074,2306445237642574139,12949137228711238430,12973573162749631389,137674257138454000,16851922141959946256,7090601001191460353,3396173574204964610,6773948210812674081,8574954131021899,2202277706320670608,17717194339796292064,4630296360879621133,17293905052370403872,288480996085465226,144127285656698372,2166183818566050368,4550502453294268930,16132013576182423585,10518754557745571424,6773948228490207711,16069086231102011183,5416246426912226721,6863836657920106240,53233327951705275,15871443609447301131,16168527394913694175,359726596992840881,17321372096304908463,136829835941177885,1971174849395165486,12707801030640918347,3618962446481585]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_2 : List (List Nat) := [[w0,w4,w3,w47,w11,w2,w1],[w0,w4,w3,w160,w80,w2,w1,w5],[w0,w4,w3,w47,w2,w1,w236,w5],[w161,w0,w4,w3,w47,w2,w1,w5],[w237,w0,w4,w3,w80,w2,w1,w5],[w0,w4,w3,w258,w47,w2,w1],[w38,w0,w4,w3,w6,w28,w1,w5],[w151,w0,w4,w3,w6,w2,w1,w5],[w0,w4,w3,w14,w6,w2,w1,w74],[w0,w4,w3,w6,w2,w238,w1,w5],[w30,w0,w4,w3,w6,w2,w131,w5],[w30,w0,w4,w3,w6,w2,w36,w1],[w0,w4,w3,w11,w6,w68,w2,w1],[w393,w0,w4,w3,w2,w1],[w162,w0,w4,w3,w6,w2,w1,w5],[w0,w4,w3,w394,w2,w1,w5],[w0,w4,w3,w93,w2,w1,w74],[w65,w0,w4,w3,w36,w1],[w136,w0,w4,w3,w2,w1,w74],[w0,w4,w98,w3,w2,w36,w1],[w0,w4,w123,w3,w2,w1,w74],[w0,w8,w6,w110,w2,w1,w5],[w0,w4,w3,w14,w395,w1,w5],[w0,w259,w6,w2,w1,w5],[w39,w9,w6,w2,w1,w5],[w39,w4,w40,w9,w3,w2,w1,w5],[w39,w239,w4,w9,w3,w2,w1,w5],[w140,w0,w4,w3,w6,w2,w1,w5],[w66,w16,w4,w3,w6,w2,w1,w5],[w44,w66,w0,w4,w3,w6,w2,w1],[w13,w0,w4,w3,w26,w2,w172,w5],[w13,w0,w4,w3,w396,w2,w1,w5],[w29,w0,w8,w6,w2,w1,w5],[w240,w0,w4,w3,w6,w2,w1,w5],[w16,w29,w4,w3,w6,w2,w1,w5],[w15,w29,w4,w3,w6,w2,w1,w5],[w15,w29,w4,w3,w2,w1,w5],[w30,w0,w108,w4,w3,w6,w2,w5],[w29,w0,w4,w3,w11,w6,w2,w1],[w44,w29,w0,w4,w3,w6,w2,w1],[w96,w0,w8,w6,w2,w1,w5],[w13,w16,w8,w6,w2,w1,w5],[w33,w13,w0,w6,w2,w1,w5],[w13,w0,w8,w26,w6,w2,w1,w5],[w30,w13,w0,w8,w6,w2,w1,w5],[w44,w13,w0,w8,w6,w2,w1],[w260,w0,w4,w3,w26,w2,w1,w5],[w96,w0,w4,w3,w14,w2,w1,w5],[w96,w0,w4,w3,w11,w2,w1],[w13,w4,w3,w6,w397,w2,w1,w5],[w13,w16,w4,w3,w26,w2,w1,w5],[w13,w16,w4,w3,w11,w2,w1],[w15,w13,w4,w3,w26,w2,w1,w5],[w30,w15,w13,w4,w3,w2,w1,w5],[w44,w15,w13,w4,w3,w2,w1],[w0,w4,w3,w6,w163,w2,w1,w5],[w164,w0,w4,w3,w6,w2,w1,w5],[w16,w9,w6,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_2 : LevelN true s19_T 7 s19_d_7_2 := levelStep_fast (nl := 239) (nx := s19_x_6) (decHints s19_P 901 [4805971930672808416,12691350161934922795,699382551833365439,6426420193082988528,16085452736577072603,12827976656550737073,2427666356818907640,16207851818367419888,12686554860997184710,17401798853767406189,4734884713584106340,17632056500060606283,6583840364822686493,14822555147311029057,153158533167577529,701915557816228620,17921682645493292798,6365875465507590101,12870015718101035298,13094414413874049207,8552946744885491893,146809187826046827,917368411468726491,14654310683293367052,11074661204263291665,658090833814711198,12736403708806118288,2840494497421008427,1953174657039471250,8552355533963312050,266278468581468011,13892393581003087881,802962484626598832,28677746855709515,4766306098245280262,12691337462114269860,2513043914422755360,153205172827212606,153155694833567714,2764694778873512480,16280547974791225378,9089073610792936176,2449995588816608800,7062460004994867808,13837104203203715830,10039931068677898241,3129232029598037,7358895749217967115,17429076740895988738,14388736591111389425,17139320234695462877,1280516610997941319,2194817639670411332,17658338226503920196,10323456448096384013,6123123414147911090,5314299029505121280,4741964605779199956,14298295501156561920,3446013419726193709,145245486062772224,2806308129148350943,4674507723382077170,16070163022458708029,16069408748319149745,18251783198583097537,17631675377935737711,2612140574089814056,16149909096420913184,15615308898560712737,5103056619820483923,843204689997771776,9079894761857203120,16069242600426635266,12268966657966669376,2738190893225877504,1006462286388273632,2634402814558682420,11835648571725491008,812607877175771658,5600733785047345076,2079351269387012276,2460287981829947875,2157352803754844672,3666063072291582172,945183557175250878,35652128]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_3 : List (List Nat) := [[w15,w9,w6,w2,w1,w5],[w132,w9,w6,w2,w1,w5],[w133,w9,w6,w2,w1,w5],[w0,w23,w9,w6,w2,w1,w5],[w0,w23,w6,w2,w1,w5],[w90,w0,w6,w2,w1,w5],[w0,w40,w9,w6,w2,w1,w5],[w81,w0,w9,w6,w2,w1,w5],[w0,w9,w14,w6,w2,w1,w5],[w30,w0,w9,w6,w2,w1,w5],[w0,w9,w11,w6,w2,w1],[w44,w0,w9,w6,w2,w1],[w0,w9,w6,w7,w2,w1,w5],[w0,w9,w6,w2,w1,w10,w5],[w19,w0,w9,w6,w2,w1,w5],[w0,w4,w241,w9,w3,w2,w1,w5],[w242,w0,w4,w9,w3,w2,w1,w5],[w0,w4,w40,w9,w3,w2,w1,w243],[w0,w4,w40,w86,w3,w2,w1,w5],[w0,w4,w40,w9,w3,w7,w1,w5],[w19,w0,w4,w86,w9,w3,w2,w5],[w0,w4,w9,w3,w244,w2,w1,w5],[w81,w0,w4,w9,w3,w7,w2,w5],[w4,w9,w3,w7,w2,w20,w1,w5],[w43,w4,w9,w3,w7,w2,w1,w5],[w132,w4,w9,w3,w7,w2,w1,w5],[w133,w4,w9,w3,w7,w2,w1,w5],[w112,w0,w4,w9,w3,w2,w1,w5],[w0,w4,w9,w3,w7,w10,w5],[w0,w4,w34,w9,w3,w2,w1,w5],[w0,w4,w34,w3,w2,w1,w5],[w0,w4,w245,w9,w3,w2,w1,w5],[w97,w0,w8,w6,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_3 : LevelN true s19_T 7 s19_d_7_3 := levelStep_fast (nl := 239) (nx := s19_x_6) (decHints s19_P 870 [16149911575358288051,13707233361141358626,16158103968648788079,2337333345127890989,16169249321557024862,49539643148001313,2337333172022280750,28348248471232606,806339921815154178,3473119875608805859,13021826131567207487,17307366567553342964,17333543460084248659,3723665398985580710,2318844404316627712,18036688027708825632,18145530359277805480,2372585559225781533,16428319944757015298,5720693506137878275,16357671990066028028,18150524654184170241,7928272544140312532,526639729307856907,3764734414365394462,17632927687582293491,6048862205950074397,16129906837510184960,68081721247993313,337782113936999600,14624987555362190155,2728846134146528,5692555085757808715,2535531746305967295,2748096410730683120,17428653752149552930,16129909501485223686,16090037566185890801,2158125147542915313,2307162569916407712,7371043196943401035,2391163119234921135,3797869770589480114,3473366248165068590,3473084703049900094,3882155886745893743,12938843371523934,6783268899759718914,154441939299608291,12749160513383625699,7378222342892544772,5400384808793077903,8040325491163096578,18405939887477871868,4516837746863460125,16131645349874843455,5413641172954184177,5420351214097294923,2644939414269916774,17816068560727187552,11609699711155172965,2189751397832651619,2643613303928129099,16083281845607728306,12835904378791836418,16480469010638856196,134909780245333233,813856631245567163,2810944542554917682,6732788113090091867,17831159037453934747,5443527155476975373,2015070360817395040,538140371691336887,6129880451083778991,6192972266892388529,17374322290177126885,2440713472205736695,17810247927477876225,12819088373438612116,7002642771984907452,6679151292047149921,13122137043543782673,7215293727516287409,830561197066940939,13142828307973570742,9779115515307363200,13093574579632953272,13525754297789934520,16071981902413646699,15280133766627048209,5425672214756199388,16344704280164442365,584844530]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_4 : List (List Nat) := [[w16,w0,w8,w14,w2,w1,w5],[w16,w0,w8,w11,w2,w1],[w16,w0,w8,w6,w7,w2,w1,w5],[w16,w0,w8,w6,w2,w1,w10,w5],[w19,w16,w0,w8,w6,w2,w1,w5],[w15,w0,w8,w6,w7,w2,w1,w5],[w15,w0,w8,w6,w2,w1,w10,w5],[w19,w15,w0,w8,w6,w2,w1,w5],[w33,w0,w6,w7,w2,w1,w5],[w33,w0,w6,w2,w1,w10,w5],[w19,w33,w0,w6,w2,w1,w5],[w33,w0,w6,w398,w2,w1,w5],[w135,w33,w0,w6,w2,w1,w5],[w0,w8,w14,w6,w57,w2,w1,w5],[w0,w8,w72,w6,w2,w1,w5],[w0,w8,w14,w6,w2,w1,w173,w5],[w38,w0,w8,w26,w6,w2,w1,w5],[w38,w0,w8,w6,w2,w1,w5],[w399,w0,w8,w26,w6,w2,w1,w5],[w0,w8,w14,w6,w7,w1,w5],[w19,w0,w8,w26,w6,w2,w5],[w0,w8,w14,w6,w2,w400,w1,w5],[w135,w0,w8,w14,w6,w2,w1,w5],[w0,w8,w6,w134,w2,w1,w5],[w30,w0,w8,w6,w7,w2,w5],[w0,w8,w11,w6,w7,w2,w1],[w0,w8,w11,w6,w2,w1,w10],[w19,w0,w8,w11,w6,w2,w1],[w0,w8,w6,w7,w2,w20,w1,w5],[w43,w0,w8,w6,w7,w2,w1,w5],[w132,w0,w8,w6,w7,w2,w1,w5],[w133,w0,w8,w6,w7,w2,w1,w5],[w27,w0,w8,w6,w7,w2,w1,w5],[w27,w0,w8,w6,w2,w1,w5],[w0,w8,w11,w6,w7,w2,w1,w5],[w44,w0,w8,w6,w7,w2,w1],[w401,w0,w8,w6,w7,w2,w1,w5],[w0,w8,w6,w7,w10,w5],[w95,w0,w6,w2,w1,w5],[w0,w8,w22,w6,w2,w1,w5],[w0,w8,w67,w6,w2,w1,w5],[w0,w8,w6,w2,w50,w1],[w142,w0,w4,w3,w7,w2,w1,w5],[w0,w8,w4,w3,w7,w20,w10,w5],[w0,w8,w4,w3,w7,w2,w41,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_4 : LevelN true s19_T 7 s19_d_7_4 := levelStep_fast (nl := 239) (nx := s19_x_6) (decHints s19_P 972 [7062213776620073540,17429496213441557026,8931836406278255142,5337574090054570719,2585099426728129348,2513049137338921822,17532272512830681568,3300899687977115417,16094445031509233628,5721370299315058962,1377523565127922864,3815720950074191823,3311306968227850591,16102336546372256322,8007436236498795297,8356073924217225256,17884320993090936864,4576772135325933756,161764460255837875,5425499356456610562,14288631842021187686,7161631562187305971,5433096272951124003,3796571896298759855,14173606776611545795,2512732280222058084,5416787105890431690,4963026381501589067,563363882999874,2612898072638992386,10379530478678112,8498342726524215328,13740250680351016482,858793259968765998,1142837732806758123,14781622387563569672,17459125779441972413,801644023581041197,16995541850478292012,16069085509812504164,14826271277868828929,212282700577228258,12839399354856906226,5466319588868645358,7056776524442426382,13741806566106247718,14637225780101117108,338551045757256882,4746512737703578443,2307001846113688577,12735815464796861103,12749326517863231668,12746506505545867492,17754516064846083262,4921110491782335324,2665769029864197867,16951183873310589675,11523390610503376998,7378220765846735860,14073576965516410699,3906364591715655715,7188310181745385318,16617144313813812639,12696971930893444273,5416779540738023972,5416732990666401515,7371067869188803372,3366513147723997003,12611965847279892127,16070765545508559908,10880649136300625473,5424025639952975392,17627086591843126118,15856026307824452249,153232640403852267,16999790198919184191,17316868246585863132,368719163342711691,2158955053440836102,16961510484188603937,4495917059228257972,6874291347568731723,9941308997878925257,17856154487114688220,16617142322621480089,7178568507157031922,16610152783471759326,2158946380425585841,17302872241792214628,2158925581369687081,4928701498338287413,14174154451245615947,17756179627050901347,1104259250804670749,7214318068439933112,19454724638305094,7498353740896805474,7629294709934907494,1140735341559406622,13542526411620869662,11510058350827934175,2159117546707188838,52345135563866609]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_5 : List (List Nat) := [[w0,w129,w4,w3,w7,w2,w1,w5],[w43,w0,w8,w4,w3,w7,w10,w5],[w0,w4,w3,w70,w10,w5],[w31,w0,w8,w4,w3,w7,w5],[w97,w0,w4,w3,w26,w2,w1,w5],[w97,w0,w4,w3,w6,w1,w10,w5],[w16,w4,w3,w14,w57,w2,w1,w5],[w16,w4,w3,w57,w2,w1,w5],[w16,w0,w4,w3,w72,w2,w1,w5],[w38,w16,w0,w4,w3,w2,w1,w5],[w16,w0,w4,w3,w14,w7,w1,w5],[w19,w16,w0,w4,w3,w26,w2,w5],[w16,w0,w4,w3,w11,w7,w2,w1],[w16,w0,w4,w3,w11,w2,w1,w10],[w19,w16,w0,w4,w3,w11,w2,w1],[w0,w4,w3,w6,w2,w53,w1,w5],[w16,w0,w4,w3,w6,w7,w10,w5],[w128,w0,w4,w3,w6,w2,w1,w5],[w174,w16,w4,w3,w6,w2,w1,w5],[w16,w0,w4,w3,w22,w2,w1,w5],[w153,w0,w4,w3,w6,w2,w1,w5],[w16,w175,w4,w3,w6,w2,w1,w5],[w16,w0,w4,w3,w67,w2,w1,w5],[w16,w0,w4,w3,w6,w2,w50,w1],[w15,w4,w3,w14,w57,w2,w1,w5],[w15,w0,w4,w3,w72,w2,w1,w5],[w38,w15,w0,w4,w3,w2,w1,w5],[w15,w0,w4,w3,w14,w7,w1,w5],[w19,w15,w0,w4,w3,w26,w2,w5],[w15,w0,w4,w3,w134,w2,w1,w5],[w30,w15,w0,w4,w3,w7,w2,w5],[w15,w0,w4,w3,w11,w7,w2,w1],[w15,w0,w4,w3,w11,w2,w1,w10],[w19,w15,w0,w4,w3,w11,w2,w1],[w27,w15,w0,w4,w3,w2,w1,w5],[w44,w15,w0,w4,w3,w7,w2,w1],[w15,w0,w4,w3,w6,w7,w10,w5],[w15,w0,w4,w3,w22,w2,w1,w5],[w15,w0,w4,w3,w67,w2,w1,w5],[w15,w0,w4,w3,w7,w10,w5],[w0,w4,w3,w14,w6,w157,w2,w1],[w0,w4,w3,w14,w402,w2,w1,w5],[w44,w0,w4,w3,w57,w2,w1],[w0,w4,w3,w14,w26,w2,w173,w5],[w0,w4,w3,w14,w246,w6,w2,w1],[w38,w0,w4,w3,w14,w26,w1,w5],[w135,w247,w0,w4,w3,w6,w2,w5],[w0,w4,w3,w14,w26,w7,w5],[w0,w4,w3,w6,w7,w248,w2,w5],[w27,w0,w4,w3,w11,w7,w2,w1],[w27,w0,w4,w3,w11,w2,w1],[w0,w4,w3,w11,w6,w7,w10],[w0,w4,w3,w22,w11,w2,w1],[w0,w4,w3,w11,w7,w10],[w0,w4,w3,w403,w2,w1],[w0,w4,w3,w55,w7,w2,w1,w5],[w0,w4,w3,w6,w7,w20,w10,w5],[w0,w4,w3,w6,w7,w2,w41,w1],[w0,w4,w3,w55,w6,w2,w1,w5],[w0,w4,w3,w55,w2,w1,w5],[w44,w0,w4,w3,w6,w2,w20,w1],[w0,w4,w3,w250,w7,w2,w1,w5],[w43,w0,w4,w3,w6,w7,w10,w5],[w44,w27,w0,w4,w3,w7,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_5 : LevelN true s19_T 7 s19_d_7_5 := levelStep_fast (nl := 239) (nx := s19_x_6) (decHints s19_P 840 [4746613185288935179,9178746287023267323,1289721633646268690,11226930602199606878,1450685850535796321,7398195263457505766,5443597756065824715,15787842404663242577,144117698315769116,16433058914446754901,1066989725489737728,3172417087196396536,13388968530524085005,12623254085120687822,3430418400297988421,17504625001921303245,7833025448528949815,3265636559821782454,13380836582813807856,11518971219898671140,17614705851237257025,1031851101935211565,13611318382014393522,2256830723383909756,295964870307857535,4946109992415605215,11166244303690383367,3024172457423724363,17867850381164147499,14635573183014089115,5827518240610812038,10511567214335621121,8238250598021988608,17993290576843616888,2698309435100648016,98800053826757591,2450344827069407746,14893705738599801344,5827378779846286846,8970147345354967907,3822977050060782543,8654554367606135591,7354883739645100546,13381269479004377425,5833804015074917050,3593658965253412111,13389583725796112829,3436522560527484504,13018499285287050736,7712049601753819978,17607022532211296212,15800050221596799773,2157925278478455908,7821813862448864004,5671233374598351724,2139691536638664518,5331618311975603419,12264062933830479263,4930795374340352947,13312375429982448539,14159172494530432702,17056992148401289159,13454060563574082752,7385846749473667017,4380988816505812684,11514402563458126623,12982543687915129701,5454470162128518204,7493106615672587366,6727757064955153612,14658309257924877259,7617446698084428214,14671543852650437478,7367497338326862747,6784078764929326747,4746515554239204251,11490404461977043288,2071510768051680534,1853125046648642715,1853901809624398257,7052357770725122527,4674457959078043147,13238243932669292046,628402461275633584,13816969310351637435,2595399524983501323,15455481037558273295,6386075812914535605,12325298614736133617,551488683]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_6 : List (List Nat) := [[w27,w0,w4,w3,w6,w7,w10,w5],[w27,w0,w4,w3,w11,w2,w1,w5],[w44,w27,w0,w4,w3,w2,w1],[w0,w4,w3,w22,w6,w7,w5],[w0,w4,w3,w22,w7,w5],[w31,w0,w4,w3,w6,w7,w5],[w404,w0,w4,w3,w6,w2,w1,w5],[w165,w0,w4,w3,w22,w2,w1,w5],[w0,w4,w3,w22,w166,w2,w1,w5],[w167,w0,w4,w3,w22,w2,w1,w5],[w168,w0,w4,w3,w22,w2,w1,w5],[w405,w0,w4,w3,w6,w2,w1,w5],[w0,w4,w3,w249,w67,w6,w2,w1],[w0,w73,w4,w3,w7,w10,w5],[w21,w0,w4,w3,w7,w20,w10,w5],[w21,w0,w4,w3,w7,w2,w41,w1],[w43,w21,w0,w4,w3,w7,w10,w5],[w31,w21,w0,w4,w3,w7,w5],[w251,w0,w4,w3,w92,w2,w1,w5],[w0,w4,w3,w92,w114,w2,w1,w5],[w252,w0,w4,w3,w406,w2,w1,w5],[w138,w0,w4,w3,w92,w2,w1,w5],[w101,w0,w4,w3,w7,w10,w5],[w0,w4,w3,w7,w41,w10],[w0,w4,w261,w3,w7,w10,w5],[w147,w0,w4,w3,w7,w10,w5],[w0,w4,w120,w3,w7,w10,w5],[w31,w0,w4,w3,w7,w107]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_6 : LevelN true s19_T 7 s19_d_7_6 := levelStep_fast (nl := 239) (nx := s19_x_6) (decHints s19_P 492 [2160533313256103413,18098753182759514391,18424316096931871675,12989145142432693088,14605396494740859442,17856419355395010752,17854467198282390913,17057045723620357719,17325874965595973312,18214746851576347858,7478164289177306727,2157912377467428299,18243896401667940151,14728684837961588683,7477887873577608902,13104549568378431100,8205509028926502364,14728684464703135510,1851268747018135244,2160820078599331739,3314138409243697047,12392981253067043208,7358306821005700278,8906901442416843675,13145076850704976651,16098190394849425020,9119550780132096625,12631255979150631878,8205353979483381601,11241113801854416772,1254190665439662559,12805511741413760278,7958387647510656609,466111414780630609,1620277151544613633,7958387339688829339,7690659773056575073,13200809943053000735,9797730495924747698,11194882334240486071,6129806871961008246,1951485053502258273,9363293390067314971,16121181116781687133,11181907170876193121,1268851892846780718,8992300307332338965,1949198254983203708,1233049149391352241,1518083705764241692,4474813015911373595,13598866950089440380,17400872212338384412,12379007455636178973,16230599077542349739,16135264357461597693,16839488003282706003,125617]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7 : List (List Nat) := ((s19_d_7_0 ++ (s19_d_7_1 ++ s19_d_7_2)) ++ ((s19_d_7_3 ++ s19_d_7_4) ++ (s19_d_7_5 ++ s19_d_7_6)))
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := (LevelN_append (LevelN_append s19_l_7_0 (LevelN_append s19_l_7_1 s19_l_7_2)) (LevelN_append (LevelN_append s19_l_7_3 s19_l_7_4) (LevelN_append s19_l_7_5 s19_l_7_6)))
def s19_x_7 := toC16 s19_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_7 : 315 = s19_d_7.length := by decide +kernel
def s19_d_8_0 : List (List Nat) := [[w0,w25,w69,w3,w2,w1,w5],[w56,w0,w69,w3,w2,w1,w5],[w0,w4,w69,w3,w7,w2,w1,w5],[w0,w4,w69,w3,w2,w1,w10,w5],[w19,w0,w4,w69,w3,w2,w1,w5],[w0,w4,w255,w48,w2,w1,w5],[w407,w0,w69,w3,w2,w1,w5],[w0,w4,w48,w7,w2,w1,w5],[w0,w4,w48,w2,w1,w10,w5],[w19,w0,w4,w48,w2,w1,w5],[w83,w0,w3,w7,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_0 : LevelN true s19_T 8 s19_d_8_0 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 724 [2180501673675503659,16149943586152196915,4920097808019893058,3131213337920081451,1963086938410543886,153155483869266356,5192135329559806496,1216736828292019243,3128609945130438187,2536418513691159403,16468377695917449248,1162491799875460661,14698901232924756094,4702515760264818987,14749305393041700321,6057645051363445604,13741919641066102452,12365630426362263736,135437271808318379,9262182327458491243,4805669960408674576,14636166905618049857,6583008463322205030,1950535501923564683,1707368636945273883,13902914076817435515,3105232494629946337,1563508495072117035,13380970040626790747,1038941860471681719,6655418229161320193,13599113587879961035,10055179322420218724,14608192613022806363,16338303942602202649,1006619445094745008,12770822820261176277,12876683086550416147,2207232083500872368,16099557167621078927,17776753037045987281,16352990952427676941,17382552180847669521,3105539949055436045,6780084454123902082,2182300449995560004,16290102670976561459,2471941710071033409,16213381977118679569,1202796499147574377,11611952616409816595,10168550585661497617,5625012547989074401,2238026300624300816,16581708573560016382,3533939295013006865,17507428120890785265,17361676859516981665,9295828851072442337,798002521393135873,351805366589301009,15122807270710930193,14258760791154294302,2169678587718910409,5503433798493936796,6778780217340796086,108369527672259014,16225088132231969505,7714752046833978549,44498468517975729]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_1 : List (List Nat) := [[w83,w0,w3,w2,w1,w10,w5],[w19,w83,w0,w3,w2,w1,w5],[w176,w0,w79,w4,w3,w2,w1,w5],[w176,w0,w4,w3,w1,w10,w5],[w0,w4,w408,w3,w2,w1,w5],[w65,w54,w0,w4,w3,w2,w1,w5],[w409,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w2,w256,w1,w5],[w54,w0,w4,w3,w7,w10,w5],[w410,w0,w4,w3,w2,w1,w5],[w169,w88,w0,w4,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_1 : LevelN true s19_T 8 s19_d_8_1 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 663 [797999936621666785,108369562027564081,2029742106760166113,12754229197852971294,798002521384774422,12766323619852779905,12784429688061786898,7257020907411931414,18309878798109499723,197280544300243974,1574941628337705648,13094413704307674635,1308728349778774197,3845425238241392563,2383304785469860755,16221492335681404498,14258711753232224650,16267418644050219489,2175637840248001873,3678081360988387371,3665965419029783339,6789232177063363355,8876791726308057899,1779451676814705475,3148169544186835291,2314315724401652475,1570380473899819010,16360244887661611029,10606095229808349875,1547966355954931635,14670670505838714033,4148116401016746897,3869448840888408888,4051131572197307227,9418453648076511155,4304201180863224619,16369228104666397691,3668528877123900337,12950415265655097342,9318384004479826323,805604225263722833,7044129124672123201,17429389582991340257,12790604541240024064,9303150527155935253,12824879212075790721,17365039995027877403,17370754990716269025,1274829929708642771,18308840147525937966,14258711002954720770,1734362061449597409,1274935481146097931,1734362061440790811,2283812198171106072,16221626121548706299,12241098369355866565,12876548141888480186,1962227063406588595,4277077533385235259,16257479663450729294,385969]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_2 : List (List Nat) := [[w411,w0,w4,w3,w2,w1,w5],[w54,w0,w4,w3,w2,w50,w1],[w0,w12,w17,w6,w2,w1,w5],[w0,w4,w35,w3,w17,w2,w1,w5],[w0,w4,w12,w3,w17,w7,w2,w1,w5],[w0,w4,w12,w3,w17,w2,w1,w10,w5],[w19,w0,w4,w12,w3,w17,w2,w1,w5],[w0,w4,w35,w3,w28,w1,w5],[w0,w4,w12,w3,w68,w2,w1,w5],[w0,w4,w12,w3,w2,w36,w1],[w29,w0,w4,w12,w3,w2,w1,w5],[w13,w0,w4,w61,w3,w2,w1,w5],[w0,w4,w17,w6,w7,w2,w1,w5],[w0,w4,w17,w6,w2,w1,w10,w5],[w19,w0,w4,w17,w6,w2,w1,w5],[w21,w0,w12,w3,w7,w2,w1,w5],[w21,w0,w12,w3,w2,w1,w10,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_2 : LevelN true s19_T 8 s19_d_8_2 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 915 [6561939826215858561,8870431105116476849,1950535282604474705,16265629328461246849,2061626172479594543,1855977593805839388,2162624954946281662,1160523184415522297,626206002792565680,10489270425131991052,16149364967988600321,16155400545570597681,827267278279204897,4049729715214420787,12732664848241582971,18095273078937237986,4576421568919399965,4009320167446360762,3693870108091037752,839264327033399931,1004612226000845183,8455283394538287126,17800203849231084567,5539700701734756247,14658852637479449579,1252245997010106751,428173102597460779,5605640566479458801,2584838802485502918,16083225568403460789,482277544770083809,7117007743294421791,5901706881480269771,16527776690939987288,4491742800873201153,2162265978245176919,16153979957237244919,680174903027986545,4996595872193098763,5843268059221006151,530117942384385815,1691544433276161036,8351557243084931464,71612801700293483,12819381404237170944,8606855764326707965,8618618340689754043,16623324014691579671,12988584148756078097,12927325119642556240,1038942285686321842,8753037728459812864,626307630443745653,10038598849179752199,8734934574868535051,543659509584458355,578720734541019143,13164152903561453200,14973305542130374918,5542910932725918751,5481772668406451910,11647134141655205393,716316243065967084,15073509512585543839,15117399989626538493,13030713442162593044,15938999029320563900,5593875208447530515,11478916395669759194,15983450852783488464,12912578795233480144,14830593957164654802,17297712790978747870,6976371684937043889,1246113660986084109,1287196054450856150,1203326467351309132,5673617095219634955,13020666470784218347,7258992582986958436,7363582251589944849,7244873691556413954,7863086361697006692,570837790]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_3 : List (List Nat) := [[w19,w21,w0,w12,w3,w2,w1,w5],[w0,w4,w3,w199,w1,w5],[w0,w4,w3,w59,w7,w2,w1,w5],[w0,w4,w3,w59,w2,w1,w10,w5],[w19,w0,w4,w3,w59,w2,w1,w5],[w37,w0,w4,w3,w7,w2,w1,w5],[w37,w0,w4,w3,w2,w1,w10,w5],[w19,w37,w0,w4,w3,w2,w1,w5],[w0,w4,w200,w12,w3,w2,w1,w5],[w0,w4,w35,w12,w3,w2,w1,w257,w5],[w121,w0,w4,w3,w170,w17,w2,w1,w5],[w121,w0,w4,w3,w17,w2,w1,w5],[w0,w4,w35,w61,w3,w2,w1,w5],[w0,w4,w35,w12,w3,w7,w1,w5],[w19,w0,w4,w61,w12,w3,w2,w5],[w24,w0,w4,w61,w3,w2,w1,w5],[w19,w0,w4,w61,w3,w2,w5],[w0,w4,w12,w3,w412,w2,w1,w5],[w262,w0,w4,w12,w3,w7,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_3 : LevelN true s19_T 8 s19_d_8_3 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 1074 [3189757036930478859,2643725459131642547,14173607242045370939,13142828292606047842,8102664154141826628,17303399202078712944,12982729747295562516,1465336341841308482,16941228892251823796,13742092941603969819,13743501420294354357,666413940851980986,10662783663933222946,12982536581141380157,1969547085560429634,14247340503432108860,13031158734820586931,12953544681076277681,10662758903819450809,3214888410322911133,3117664290463686813,6576552171756272291,14546268191111886260,16341539988512611587,10028480293897352531,11181465199342017419,11357404996911803291,16960861956675852607,13066413778054830827,12365630426369970609,16999807056350059435,12594943348864889899,13983655866045033707,1089009238766722290,1591566295270138354,6596455902905908321,1991067895397518171,5592252115842220827,4806514240023327292,15724937962824944956,18023160456697167012,2374173323743596320,3869499957519778336,3117664290474728283,18352748143955321043,148376560690281504,13054858215334234905,12365630426369970609,949148044707601323,2373906219007937836,13623120045305175729,12760961710591672510,1021528433572781758,1248041013242167391,1853187101792737461,1489593199046816045,1007288621413974740,11206628646151778630,3654802495170906893,13408818455917343411,10950982297089452625,1211757156456536812,1099143088802160397,6128573420837851348,15688484021629292753,2598964973413185495,2180707878202451751,12779832196570306741,2096741784521421240,16357672580281683441,2539451486328446801,16105701174725854293,16141760849019138096,1258733903732140817,4702234185745886187,4980676816723324225,1724932395565924673,15847584192597270193,4331693694503398451,16941754115192801713,1217292735246094800,17429705806786511553,8258366538146124162,14671544136628454183,10030415270499822010,628456318366539999,4483776204518961186,6462913653006641787,11177425448943194933,4703078623611034011,4157274568137608011,700804091114229387,1290479966032097759,10059943992430959647,11173794804094749470,10023674163633101899,11284783791227177755,12775337863937760156,4701967737198970756,3268746825661722891,6137638012938032213,868309714464756193,12687837592204522459,12411384830373201590,16999700422498496785,1447290173758116884,14822157654858929172,4617777344]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_4 : List (List Nat) := [[w0,w4,w413,w3,w2,w1,w5],[w0,w4,w12,w3,w414,w2,w1,w5],[w0,w203,w4,w3,w2,w1,w5],[w0,w103,w4,w3,w17,w2,w1,w5],[w62,w0,w4,w12,w3,w2,w1,w5],[w62,w0,w4,w3,w2,w1,w5],[w0,w4,w12,w3,w7,w10,w5],[w0,w4,w46,w12,w3,w2,w1,w5],[w0,w4,w46,w3,w2,w1,w5],[w0,w4,w171,w12,w3,w2,w1,w5],[w0,w4,w171,w3,w2,w1,w5],[w0,w4,w12,w3,w2,w50,w1],[w0,w4,w109,w3,w7,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_4 : LevelN true s19_T 8 s19_d_8_4 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 929 [9417223324900930227,10644604699797556011,4049214915661195579,3762673529095127550,12793511709661836059,4304201756820069141,16369263289038486523,10643054388433198613,4285307047693200171,12976008706398038843,3254882133537239728,1536523880415630421,12736401509782852894,7710500193240820537,9474228035813183595,3315214483351025587,4013564018187514035,13020386688453261368,6569444721879110833,13479189001582676779,2449995588816662499,13449917699806693248,17994877413281238871,13164069063543200576,3761689086578078470,6463018345514988083,17978258810427085195,9273106799034635789,1381245218108520577,1229600805599056196,6871951997308678635,1202885423782559419,12757316861095411979,12761817821103135255,1951661018231954193,3450244534346914737,18354526793820663472,8506735328305575437,17378934762376028139,1229976501099151633,1620400822892230598,8962657791220526366,14662772572282649803,12454136069335422253,14610154081828410959,1129027652831387898,18068752604020791738,15765183759556287648,9661928862824602642,1231747145529341963,1455422111917095996,2178623701451347009,14559888079661568428,12442555105251934657,7498698748098358289,13915117979791651083,17565869349983230817,1612594590860616253,502067546931618993,1274882391097870586,2115308301038431259,1151545994567721204,13965963550692920250,7273835398343803331,1855795384195066897,13141706072300851484,12763112837326834560,17600863464323754801,12646388880853348357,17370489157270077695,13955719402383792901,17369090808996173338,13122382960143298819,1110154247794691505,7044129936376205672,15815476055652400091,6563393158702504724,2088294445381170609,1286862988291857403,12762552473665461211,16145899285739805725,12817402871819571423,476844477426941,13874195930456699067,2202788114776198144,578815982984630752,3103741091940920081,12976090072954432356,13309574077956238098,4195589839014901173,1463407124451171866,1]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_5 : List (List Nat) := [[w0,w4,w109,w3,w2,w1,w10,w5],[w19,w0,w4,w109,w3,w2,w1,w5],[w24,w0,w4,w415,w3,w2,w1,w5],[w0,w4,w416,w3,w2,w1,w5],[w417,w0,w4,w3,w2,w1,w5],[w75,w0,w103,w4,w3,w2,w1,w5],[w0,w4,w3,w2,w418,w1,w5],[w75,w0,w4,w3,w7,w10,w5],[w0,w4,w419,w3,w2,w1,w5],[w420,w0,w4,w3,w2,w1,w5],[w75,w0,w4,w3,w2,w50,w1],[w18,w0,w51,w3,w2,w1,w5],[w0,w4,w51,w3,w7,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_5 : LevelN true s19_T 8 s19_d_8_5 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 748 [4806400461307413985,13050054402427872299,12804906999929484728,12370011868103815857,1463407789851480860,4912160590538387518,6576861023639919403,7714699231494320817,14034953858352480526,13093574579632952498,9225656932792711624,11797761121781953603,4258350480302508859,4292696989284872331,1953251322584359739,13106384459457598261,2175716599063587714,17164398725810567648,3581236056965134904,13477215789890177800,135563443007328176,12935105776337824606,1959544688292934704,626135829596058499,12752799622704246875,1202429893374360335,2925565719455588382,10039109824731632936,4481705634326285089,12694258851918883451,9897096588767200950,834450955718748505,10932955918019715401,2168647844684852890,11221030288778965737,5710021073125227003,16235923118270845204,1923847497217806674,15904991823145320875,14402826190494414293,576936303439778273,16158945167028445211,121738455876765630,12718265427688456219,2163383389559782155,9897669230182924769,11139012712759333049,13369315416075754394,11509506968973286289,2170147185674414523,13337742355840633065,772837496241855377,16180185279432800699,10417635799710173585,10448683192323475712,2166399654248943646,3690615518687170704,8206482405119110011,18006427328079152286,6775105850084831201,8246676896933093355,100417583943720651,1953247583166272597,13455271039696484533,13597992090011350969,14653857723606639116]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_6 : List (List Nat) := [[w0,w4,w51,w3,w2,w1,w10,w5],[w19,w0,w4,w51,w3,w2,w1,w5],[w18,w0,w94,w4,w3,w2,w1,w5],[w0,w94,w4,w3,w28,w1,w5],[w13,w0,w421,w4,w3,w2,w1,w5],[w0,w94,w79,w4,w3,w2,w1,w5],[w18,w52,w0,w6,w2,w1,w5],[w18,w52,w0,w4,w3,w7,w2,w1,w5],[w18,w52,w0,w4,w3,w2,w1,w10,w5],[w19,w18,w52,w0,w4,w3,w2,w1,w5],[w177,w52,w0,w4,w2,w1,w5],[w18,w0,w4,w3,w68,w2,w1,w5],[w18,w0,w4,w3,w2,w36,w1],[w18,w0,w122,w3,w2,w1,w5],[w18,w29,w0,w4,w3,w2,w1,w5],[w18,w0,w3,w6,w7,w2,w1,w5],[w18,w0,w3,w6,w2,w1,w10,w5],[w19,w18,w0,w3,w6,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_6 : LevelN true s19_T 8 s19_d_8_6 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 872 [13197556614596013884,5527090208324104684,6583008463322158689,1953156726136811659,3133321903948385460,13973754160123423611,12989140499999886517,14246111870445094322,13818670601972723717,17491987284065258684,7255614334264590821,14462665583287278417,3876680868152654517,8121972701008711859,1681836604735043413,3975414822988093687,3711872138920818483,483768237234041147,8454767734299316707,137111324331599198,2162265996503005022,1420789704799684583,8753593837823948149,9255029962035148667,9914707597010790279,11026701606695580085,12733084004378149552,4903869160452983984,867142720361325323,14632291616571981836,12818092477176304896,12818224413521524656,3714875042339629874,13706107481365689219,16190491180217268303,13600646435965063013,9489993946704784162,4424697791196136695,2500108894093573302,18383544399615453743,9742328001036692346,14633389244837355627,9991950982592818783,1979118915673826218,8206317077711974839,538002042667281310,13189672701642119063,13094030610573776240,8680696489451767573,3653264000626133367,483767629286709547,8609043493781203729,13239305760361117561,11202547356098079610,16181433598156934763,16221520686875680412,8599375224085159425,16653806214815541079,16149373779469082185,6272230816241897653,1780453856798340981,12988584148731984055,12756465217977396016,682146941538140390,14656064173374177297,1751826728194129228,5463626296131067937,7256622725057330497,14295750469352432134,2357083764196843107,2315165902287561227,2245997360837965408,16597159590951339587,147248843495335089,12974664141241496352,13331976657280853188,4680573403878089412,17632735372111311887,323838757696]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_7 : List (List Nat) := [[w0,w4,w205,w3,w2,w1,w5],[w18,w0,w3,w93,w2,w1,w5],[w65,w18,w0,w4,w3,w2,w1,w5],[w422,w0,w4,w3,w2,w1,w5],[w18,w0,w98,w3,w2,w1,w5],[w18,w0,w4,w3,w263,w2,w1,w5],[w0,w4,w3,w2,w206,w1,w5],[w18,w0,w3,w2,w49,w1,w5],[w18,w0,w4,w3,w7,w10,w5],[w0,w423,w4,w3,w2,w1,w5],[w424,w0,w4,w3,w2,w1,w5],[w18,w0,w4,w3,w2,w50,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_7 : LevelN true s19_T 8 s19_d_8_7 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 709 [4191587614303891939,12905970399555739710,3762811034213609015,6558842543452304155,4301213688946952368,14651913816722431902,13005044663286253024,16383580120821345090,4903088065331087425,7858619788632384267,10747034341248554466,16360244887661579019,10606095229808349875,6168184474366588851,16400195811805991307,3762820823881076979,8878905709806762036,12833892415560167603,13092726845792761121,4301776776372887730,6782949951127806558,3133154280090022372,16336159716813222446,12991163219484887106,6782950583505783616,2356802603770919219,13355729625309317921,8661329802236073397,3104637385179870072,2931316761870139691,2605372142646470692,1884671379998105950,1956165442828689950,12851907408522256865,2174028037043174177,2604296791887066180,2171266214040576651,3667089213364913284,16311547339805418606,2611514277178820193,12782999279546185318,7688148903709252369,8859004815730434326,2190244093761799905,1108380041086394849,7044129412481085725,1279334631734659313,18319415920929519675,4254559434954181381,8879835889538282424,8879826584081210171,13491512603582356283,3331462215663090491,4277312836336733131,2604250627725976030,11707995798650955816,2675615483292005026,12878923508727525899,1268628602899069743,16293480165492738971,12689736413701828101,842361192721352193,575907354558644363,2162265611204939273,1966561]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_8 : List (List Nat) := [[w56,w0,w264,w3,w2,w1,w5],[w87,w0,w8,w4,w3,w2,w1,w5],[w87,w0,w4,w3,w6,w2,w1,w5],[w21,w87,w0,w4,w3,w2,w1,w5],[w87,w0,w4,w3,w77,w1,w5],[w82,w0,w8,w4,w3,w2,w1],[w82,w0,w4,w3,w6,w2,w1],[w21,w82,w0,w4,w3,w2,w1],[w82,w0,w25,w4,w3,w2,w1],[w82,w0,w4,w3,w2,w77,w1],[w56,w425,w0,w4,w3,w2,w1],[w24,w82,w0,w4,w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_8 : LevelN true s19_T 8 s19_d_8_8 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 760 [94643985577934976,152614293203076177,6793881129029075458,144713331530144227,3527744295919465760,8911070101022575381,17875059609044410402,1228344850760016400,7753944090916761841,12835887141191064427,4661788709223461811,6071505784396034228,2451880925334675780,2516652546079596064,4268044327367275442,1308498767823053349,14009408879934449841,12948045823065765595,2382188164744238384,12793412879358442322,12826291006407424179,7350481224452846656,12836299229344309760,4490879862473732643,16311565327977800971,4300415744109716102,6784868700067340769,16171031739341976288,1152957100767314062,12685515077362495488,2014773273319936008,13475335706544917323,482565945469643698,9570286680801794,2314885427737665538,2318826090557079584,10644604683930312736,12835841828874074427,14829629592318381096,9276015212279607405,12682154143446500064,18305074251046095629,10644604699923056922,12889351563049619259,40216197055146763,2308376299849113728,1432297516842092720,1851289224337012192,3148051461882437662,2440986321643876459,2308130028298182688,207728601565626400,2167272531879137794,2360462523622100992,9276015212279607435,362821260882772704,1301505245461524651,13517188928879966638,2571620824017573947,12950550489879261755,3357631093983462328,4292978533649856827,4292971584610874297,2141808224951309241,10643054414159003057,2066878806297]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_9 : List (List Nat) := [[w0,w4,w85,w3,w2,w1,w5],[w104,w265,w0,w4,w3,w2,w1,w5],[w58,w0,w8,w6,w2,w1,w5],[w426,w0,w4,w3,w2,w1,w5],[w15,w58,w4,w3,w2,w1,w5],[w58,w0,w4,w3,w26,w2,w1,w5],[w58,w0,w4,w3,w11,w2,w1],[w58,w0,w4,w266,w3,w2,w1,w5],[w0,w4,w427,w3,w2,w1,w5],[w428,w0,w4,w3,w2,w1,w5],[w429,w0,w4,w3,w2,w1,w5],[w0,w430,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_9 : LevelN true s19_T 8 s19_d_8_9 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 987 [2315044281045754336,2356473458631794720,12693100546165443336,13339101353964864035,123385922258633655,6577217753820647451,3148169389031142767,13347424346559197947,7138032850516851603,6980412867923149344,2452341425356780910,13093574557740776224,12912018819818154760,7953602509689501616,15809445381568584550,13022598128456109488,2460930026803044900,9643001014586144,67604512391242272,1237909493408395810,2738223895824826880,433098879481683970,16287235196067032326,153124725634554881,8874257864357724802,12849475671146267266,2716333755606375201,13813155451799020171,2172392745428237103,8102108643535457645,8246684066039427698,11718964649318707314,2458966693404374898,16149943586100617248,2451006287752280977,9574362826756336,9487451314803843106,12862992000854206603,2460294399861139640,8680858852755907211,10644576715640023474,7710766310364525488,2603837195348979819,3148071813619264260,3302597958520610,2315378640343118370,144150509923185888,10385865898316672514,144682232132647227,9418226053579125250,10055174746848110731,14173544438536285051,12835923189741171237,2459000730353633161,12691796523580896176,9370592391269516982,144150510425874608,144687078817536846,16077289927408156962,7353809082793833555,2893585693480144378,12721267827438827956,15785639765379054379,2450487071519478171,2891788265455624704,12872029334816433192,12865420885701109799,18099881944336702241,16221444556451621810,794926773602643489,12799689165896712834,6568540745699628311,12752839214518244785,144680345676160523,153159779349561918,153155441969717534,11797244798253597216,4270455037358243387,9490689382738836235,4274955856643339579,13491512604261628795,2178540711056243515,11401808111260602843,103608000635825]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_10 : List (List Nat) := [[w0,w4,w3,w68,w28,w1,w5],[w0,w4,w3,w2,w36,w1,w63],[w29,w0,w4,w3,w28,w1,w5],[w13,w0,w4,w3,w2,w1,w74],[w4,w9,w3,w2,w28,w1,w5],[w431,w0,w4,w3,w2,w1,w5],[w0,w8,w6,w2,w28,w1,w5],[w0,w8,w4,w3,w68,w2,w1,w5],[w0,w8,w4,w3,w2,w36,w1],[w0,w4,w3,w47,w6,w2,w1,w5],[w0,w4,w3,w47,w2,w1,w5],[w0,w4,w3,w14,w6,w2,w1,w63,w5],[w30,w0,w4,w3,w6,w2,w28,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_10 : LevelN true s19_T 8 s19_d_8_10 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 725 [16167484942905267687,8207069258216578641,6797995749908487801,16623314327188233079,16647518671046668367,3348833043971434754,8606861672798348985,13234807959012368411,6149754243079711611,16669324048527228504,2202796083705748997,14918025020068032992,538016838028635775,1039090678937094007,3310558435794596327,7762922382913419185,11376126105626261390,8207442947064586334,8122063839015469086,2194729069410978679,6806470345012611957,2204362172488446441,12819247857843728864,589411794656720756,12689738230657451269,794797489293130496,6558842543393505408,842449175126411440,11385634349591892734,3315282567241795439,17304560940836978699,16086928238795223091,144222803384541474,5404323001152700902,8421925860374999776,797419386604806256,12704654640354230448,14049260564300215733,12086107791017904896,5425463187832438937,482002844095284912,121626876904472071,3290473409067782,11376184987659993089,16149452929010622494,2459000719433269793,12733840750018531468,12889314756635890215,12031037327193416257,3310817029537292528,13988929141893034594,9367522420309164044,10088661901506544208,657528393047081474,144686599568339483,1945752614920389122,268311158459175088,2512800245462122530,3311759050516527289,3437015880808041410,471867285024013260,3311466879266193442,11020923064945786082,3264982997939211700,5711673953227918235,17633914283893080394,167693]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_11 : List (List Nat) := [[w0,w4,w3,w11,w6,w2,w28,w1],[w0,w4,w3,w11,w2,w28,w1],[w0,w4,w3,w6,w68,w2,w1,w5],[w0,w4,w3,w6,w2,w36,w1],[w21,w0,w4,w3,w68,w2,w1,w5],[w21,w0,w4,w3,w2,w36,w1],[w177,w0,w4,w78,w2,w1,w5],[w0,w4,w3,w93,w2,w1,w63,w5],[w65,w0,w4,w3,w28,w1,w5],[w432,w0,w4,w3,w2,w1,w5],[w0,w25,w4,w3,w2,w1,w74],[w136,w0,w4,w3,w2,w1,w63,w5],[w0,w4,w3,w2,w433,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_11 : LevelN true s19_T 8 s19_d_8_11 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 837 [4806514119385556704,6985611247742067456,335782202717184480,17303633690471170052,8061614642273731373,2203914158871937712,13496727236202504240,16201400595439946672,12682307003354820642,16149951243757391881,291397766776369041,1465284621908998942,1539039563025165812,11194642021397705439,3391774544039503,21193095758619840,2812130730946236425,565346578886763,144688663148647417,10393062987865915950,7039930562874947849,12334158395095233051,12696456293942738118,171307354276360489,2163821705211463308,3508316415620090732,13093565370769409365,4662364269752093700,2573244897032829696,506380837349694982,121626876899942507,3290473409067782,11088021367648092161,16157670511403579707,6579382466981666401,11059030762835303338,13338422950931177111,2476577241167473297,15790228953008076920,12877955313460527794,10041720447249003191,13092627514314121106,2478551026004673093,16538719237081763625,10646110763042071959,13373354334898723641,8041626532559158935,5263468357739904670,13338414946679044425,1989069008569727893,13401480736236278201,1268830997316042395,8100574853546764699,248787634150114992,12707850958192773376,867981942295146501,2141989473770733760,135422469297454513,10378864208783046750,13092988563293428619,2336078492675562405,3117249747888519970,1952938962420175796,12950868940230369713,2315415366538607290,4468136325111906818,2427512882917933570,12889616598691876868,1162493722403478039,153155476391100763,3148045850779521457,2339600577275]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_12 : List (List Nat) := [[w0,w4,w3,w2,w36,w1,w99],[w0,w4,w98,w3,w2,w28,w1,w5],[w0,w4,w3,w2,w434,w1,w5],[w56,w0,w4,w3,w2,w131,w5],[w56,w0,w4,w3,w2,w36,w1],[w0,w4,w123,w3,w2,w1,w63,w5],[w0,w435,w4,w3,w2,w1,w5],[w24,w0,w4,w3,w2,w1,w74],[w0,w8,w4,w3,w110,w2,w1,w5],[w0,w4,w3,w6,w110,w2,w1,w5],[w21,w0,w4,w3,w110,w2,w1,w5],[w0,w259,w4,w3,w2,w1,w5],[w39,w4,w9,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_12 : LevelN true s19_T 8 s19_d_8_12 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 971 [2315659587004408288,144685863374187296,16256623701267448322,16075916805625898498,1234463752504543794,1995282839050915867,2963974967720411307,4806514611363942953,10543403594135704130,298393278656656459,13236844223139610642,934200713202569762,10995742496492929218,834450955718748555,10788790246898262345,6598258731422955899,10995698687826334137,16842230852621154587,661467194662612993,13682088537382126000,5240136677881414120,16767429309464711648,506380836598914561,40532840067358827,12730281622505193904,207470139006827274,8655357600235381022,12948450203403428472,2324493699273927469,13309744078628360251,6582902951705230770,6222349814800778276,2668451136560542246,144680345677989128,12803833958074367490,4951625027543152564,12804044905362129537,842449312598917300,2162290908563898882,153204924985577883,10859216786598003169,13524269015013504919,12950550502764821939,14679935551943695129,10644604871040544965,4509151317460597550,12761439587536550715,10491438494799125657,10791066578223085883,144761155712793369,1490890536083208994,5427142482033578161,12847480470573374299,12973534285811162611,12691713298600197031,2450523518740079796,810843517686248370,4775313860237927348,12849071163368096018,2460572549078265337,5425749200743853019,12950138435280183392,3544531966165203843,4274955451328314123,1025531448457386843,12973528169777857026,2332871352890587968,585662024525761282,2314885530818568203,13238624709293159392,5412002204447048323,13093289784376642331,842449312598917300,2314887845523700514,4292978535315808288,9572230927352761,17632912711594213410,5415500639993246733,8070487917647410726,154160360460525575,12642300273772069378,8410343985373110141,10644604699924263051,2306441273646653499,2]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_13 : List (List Nat) := [[w39,w0,w8,w6,w2,w1,w5],[w0,w4,w3,w436,w2,w1,w5],[w39,w0,w4,w3,w26,w2,w5],[w39,w0,w4,w3,w11,w2,w1],[w0,w437,w4,w3,w2,w1,w5],[w0,w4,w3,w2,w438,w1,w5],[w39,w0,w4,w3,w2,w439,w5],[w440,w0,w4,w3,w2,w1,w5],[w441,w0,w4,w3,w2,w1,w5],[w13,w0,w4,w442,w3,w2,w1,w5],[w66,w0,w4,w3,w6,w2,w1,w5],[w13,w0,w4,w3,w6,w2,w1,w172,w5],[w443,w84,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_13 : LevelN true s19_T 8 s19_d_8_13 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 853 [157431696093544994,2751176159979942066,2162257983344598818,144680475028878514,2644208936732860930,2441033481544467632,9572230927097982,3324826560668508194,16319681825671406220,16311539819486425738,6568696053512647234,3437085630734738866,2371345187835645115,10027460981915009602,8698907064391299810,10042501502517513867,5631162759797160734,11718984340705911472,11178545260507410482,157065245927256610,3315214516360323586,13347420396379570690,12826816896380255123,12718740427335054521,2306408166813998592,8884224411765421280,2888016253973477963,813844306376459304,2315055884570143664,12762552495207620640,2314304996808660157,2892914645222432770,1576895946762936923,2441411122883441182,2166709000219024174,3148722417471488738,2371340791171756795,2428041778631426626,3076709660299407899,10060514801476144046,12817841072303628830,409970633785352680,12757299337897214555,12761800224622123543,12718546971418319633,2315378777472039723,2314889653987057696,153225818198253600,4288464930264449505,4270451157613913018,1962192005076399028,12950166165412624443,13419419825172358071,13525364884660009907,12762564387914412003,4746897615249859517,307726919293534276,16145422395812444946,144728745755247235,1520839351059218466,12988574841185174034,4923631006436206512,16099813211473308400,651084636663257345,16077297276476002640,1643815312744581633,2157699339176714247,1818232391861408448,153271338869168794,13093574598699227451,10572502188430158600,4292241725081627305,10644604319906314937]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_14 : List (List Nat) := [[w13,w444,w0,w4,w3,w2,w1],[w13,w0,w108,w4,w3,w6,w2,w1,w5],[w29,w0,w8,w4,w3,w2,w1,w5],[w29,w0,w4,w3,w6,w2,w1,w5],[w21,w29,w0,w4,w3,w2,w1,w5],[w0,w4,w445,w3,w2,w1,w5],[w104,w84,w0,w4,w3,w2,w1,w5],[w13,w0,w8,w6,w2,w1,w5],[w260,w0,w4,w3,w6,w2,w1,w5],[w13,w446,w0,w4,w3,w6,w2,w1,w5],[w96,w0,w4,w3,w6,w2,w1,w5],[w96,w0,w4,w3,w2,w1,w5],[w13,w16,w4,w3,w6,w2,w1,w5],[w15,w13,w4,w3,w6,w2,w1,w5],[w15,w13,w4,w3,w2,w1,w5],[w13,w0,w4,w3,w26,w6,w2,w1,w5],[w13,w0,w4,w3,w26,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_14 : LevelN true s19_T 8 s19_d_8_14 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 890 [10376464930976959408,18305074199771414784,1534353177516572946,11168977318967312405,12725777315311655937,12083355990975598681,220396072413956026,76659247886577158,3096556833642952016,801642933164117760,11194758433691339588,43791546573931844,1084173589751679842,4248890160178006422,43224185677285327,1780348830696428988,2038707629887715505,12901494274492448924,2163821657166187321,13105627754396652988,7358890289382077504,8140693947945119803,121738043530805967,288424165268914526,1947815294028250094,12707757029360927152,6817237053301897992,1181503678203171296,2441099949841777925,7712614153964226969,12877955943151698027,16202549925657991090,801082957972374708,5971496046142993120,4818570146442387456,10339708932980723208,6625470093530537475,7910251731330473474,12733840774520682464,16171586991456126896,13557242391309611126,14997514720996564469,2017614076741551118,827267581525835780,4808831462096796427,2450523346836791332,13915542315596304272,3247622006549959186,587069231466585122,4286178558028001803,1950535077142245387,3148158367738004049,184657483465208571,4468169110739615776,13339101353964864002,16213557048740756371,4819165993462931969,2157823747476818596,2769713917570768784,1309404008633286544,7721404115287350770,9380439489153250994,308289899210211360,9044448234041376,7778299426249712911,13003865893065858562,1977565014862295473,2843926027410295271,16851908950607393511,16158160046257020421,4949770411361775094,16136711885847745247,15686648593322996001,6028686800983800247,10055154349867996555,13021811680057723682,2848396687632283833,10417426280082944667,6168539626346886064,171090134872098]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_15 : List (List Nat) := [[w30,w13,w0,w4,w3,w6,w2,w1,w5],[w148,w84,w0,w4,w3,w2,w1,w5],[w13,w0,w4,w3,w11,w6,w2,w1],[w13,w0,w4,w3,w11,w2,w1],[w13,w0,w4,w266,w3,w2,w1,w5],[w0,w4,w447,w3,w2,w1,w5],[w13,w0,w4,w3,w448,w2,w1,w5],[w449,w0,w4,w3,w2,w1,w5],[w136,w84,w0,w4,w3,w2,w1,w5],[w450,w0,w4,w3,w2,w1,w5],[w13,w0,w4,w98,w3,w2,w1,w5],[w451,w0,w4,w3,w2,w1,w5],[w13,w0,w4,w452,w3,w2,w1,w5],[w0,w9,w6,w2,w1,w5],[w0,w4,w40,w9,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_15 : LevelN true s19_T 8 s19_d_8_15 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 929 [1463029620794334704,2475843720672567115,12844900633999088859,4261012738260764856,16623358751108808114,12264062933844820000,3098514868935157331,4901119123844705092,3310371134730592032,2162394135907197156,11181786992633446914,4629747824833800626,16193540226793276080,11168942125446335410,425879327917215712,13054602898906717054,8902362562995538264,11004910225407552299,2315073586085726498,12691796523571843106,578062203347338934,16158945167028445275,121668087132587966,12718265427688439835,2163383389559782155,8875262442832003553,10684020617339677483,8664407509408883218,2347108926834774648,13164056936869206864,2355525932563857926,8870431105116472356,1275224925061362001,13479189001582706971,2450556469592990176,16149943586100618208,9572215123107345,12944394474591330338,41130677142784184,1183157012267382969,3578852843819641659,13455264414363753235,576807245487088163,12700221365307944987,1947815294028249856,361889250046116272,1368544191521468603,13342298733226624481,6071505762813887154,10531582734284958020,9764404377231121243,2308396217637153063,483767528872587701,1202887374822676539,12949453905238627348,9489563465614982037,13526978838774093745,10644604871291158451,4509151317460597550,13372229327322168123,2166769337832651667,12870042760263218105,1460648580582913090,5425583155226815275,12890035677567246987,10744211367425747379,5701804176572088832,3310839449895502640,2237236350296068,2440769552024340415,10821569589835399995,15921034034722254320,10805162647284493811,3022985115475238659,2450084500787298175,7381601049129263616,8132084163860330251,238567666895336203,17831917730252568416,16069532723777856285,2195919463321110577,17800204691375609206,108191545]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_16 : List (List Nat) := [[w81,w0,w4,w9,w3,w2,w1,w5],[w0,w4,w9,w3,w7,w2,w1,w5],[w0,w4,w9,w3,w2,w1,w10,w5],[w19,w0,w4,w9,w3,w2,w1,w5],[w0,w453,w4,w3,w2,w1,w5],[w104,w0,w4,w3,w1,w10,w5],[w16,w0,w8,w6,w2,w1,w5],[w15,w0,w8,w6,w2,w1,w5],[w33,w0,w6,w2,w1,w5],[w0,w8,w14,w6,w2,w1,w5],[w30,w0,w8,w6,w2,w1,w5],[w0,w8,w11,w6,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_16 : LevelN true s19_T 8 s19_d_8_16 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 803 [3510286578322028363,8875235300284346547,8587809769436177995,525645114150713239,8753027462323009287,537999128852371419,16573329998836337676,16080070712390106289,2158548816923524913,18430068199094607620,1282172064463866921,4746637281043013579,3310626571854115090,10055226447932103559,13382646084899299163,13020671450895989434,7256600045684917860,8534967031039773486,17869357627480634978,13099583505530293094,7547904724990382513,8534798164540750271,13126720965585844918,12826850305558071796,807000925641865076,13094035009526516571,8875235300546719220,5417442381700418635,7053963494507537920,5425521564240359777,3593680851365990859,13309744061510891707,6148739934912690868,13194263464177980903,8895092067633924977,6591219314011426997,9203030777393804727,16149435339457413047,2163387113065225813,2189283117321170917,13141713608227102411,7473274663557869152,2525169484317414702,4629894695012670963,2644213700929675810,3674970418764242722,2315417436715765554,16146862548361343984,3334987951340995393,17502230532426269407,541240688956792697,795786127387787298,18085536672711475,16149908401191649312,3332736169446409013,5324173151874244640,17987346254195187646,806794274424268845,4103381733285159694,4747397836480523762,3313171212486696894,16138699782680076248,4453834928440880770,16087099907751486003,5705429771985242177,3688645036839460649,13971402712092521227,17635468007484406269,17429508645806094637,9213412961685625133,16096470320079625315,12703285541373881681,4950594183400464900,5715594917015064139,10805033030178065220,2475838793809019699,5468288322806424139,3335784089816156974,3593647425455868706,152637087196132145,5035942758590841346,17718322156332403471,1050147086655070039]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_17 : List (List Nat) := [[w0,w8,w6,w7,w2,w1,w5],[w0,w8,w6,w2,w1,w10,w5],[w19,w0,w8,w6,w2,w1,w5],[w0,w8,w4,w3,w7,w2,w20,w1,w5],[w43,w0,w8,w4,w3,w7,w2,w1,w5],[w0,w4,w3,w2,w70,w1,w5],[w0,w8,w4,w3,w7,w10,w5],[w95,w0,w4,w3,w2,w1,w5],[w0,w454,w4,w3,w2,w1,w5],[w0,w8,w4,w3,w2,w50,w1],[w97,w0,w4,w3,w6,w2,w1,w5],[w16,w0,w4,w3,w14,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_17 : LevelN true s19_T 8 s19_d_8_17 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 771 [16967862203613574342,9155148636580077547,13024372491693382694,14367009917181493204,7261140387230512324,16594467971507440651,7052579794272779713,13343592178175987385,1582088065355087339,7052468069534392299,7088908145751539387,5466231636889050610,17867579306175358539,4746578763689358950,443048374129335918,7353077172462547942,5430899567294308534,17745983836662920734,7258086106861921993,12703287513912074302,12733398304099027716,5456724427532878052,1091197141086784587,5434897929069703787,14035643384861110751,7362905850787961330,7257098584191864395,5416817547408619083,5433089502726108287,5433112594379564574,1607808169853989343,13676283549494746609,2157616136726191602,5985039757861740887,1778383581193172241,16270208881950922775,2189278563353759922,12817703564563952353,12779827821029406316,12761915016058183185,18095377244811778837,16579520399492914097,2158193849853406387,17394686043569196903,7040927584411350813,18208588392339531291,8205398412955084507,13117693132972523112,1973058752784767841,6968787579882399670,13167224271881483787,16581914209541356399,7953884481199400113,5441683045818761982,14751060416726271159,7126024703516128709,13140179193256699062,13021512590125675696,821145088040522935,7761022347988218294,7257070775520179963,14656625368722983726,16594469725550292555,2550858465567923,12324857647558930459,626013545574370224,2162266435830800272,4612844911838757353,2667674326425879563,13023216195019755956,2173030930059495124,2473921207614152507,13669025282262955281,2503059239974169382,14016761366543774948,2489472812591515848,16437616040615981653,9344943871506686641,5355588247225245826,6864680614243868154,9153204162311090452,12266999]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_18 : List (List Nat) := [[w16,w0,w4,w3,w11,w2,w1],[w16,w0,w4,w3,w6,w7,w2,w1,w5],[w16,w0,w4,w3,w6,w2,w1,w10,w5],[w19,w16,w0,w4,w3,w6,w2,w1,w5],[w15,w0,w4,w3,w14,w2,w1,w5],[w30,w15,w0,w4,w3,w2,w1,w5],[w15,w0,w4,w3,w11,w2,w1],[w15,w0,w4,w3,w6,w7,w2,w1,w5],[w15,w0,w4,w3,w6,w2,w1,w10,w5],[w19,w15,w0,w4,w3,w6,w2,w1,w5],[w15,w0,w4,w3,w7,w2,w1,w5],[w15,w0,w4,w3,w2,w1,w10,w5],[w19,w15,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w14,w6,w57,w2,w1,w5],[w0,w4,w3,w6,w57,w2,w1,w5],[w0,w4,w3,w72,w6,w2,w1,w5],[w0,w4,w3,w14,w6,w2,w1,w173,w5],[w38,w0,w4,w3,w26,w6,w2,w1,w5],[w38,w0,w4,w3,w6,w2,w1,w5],[w0,w4,w3,w14,w26,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_18 : LevelN true s19_T 8 s19_d_8_18 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 954 [16337663304191359460,2511638779666807553,5666290175133756850,2485707727483969539,5088966747371799042,9795894347131644654,14181781019254652863,13529455524027105220,17843138706955747022,17414062899281007685,15904018660929248391,7087308967720902499,16078198447112986098,2160096333587675009,2702686566978163848,4695708356880990687,5430351787484524020,3174242500689615947,4486078699644357105,9593149282594419178,15791400262580970021,2871077709858226914,5499703445233215266,10200063946413828670,16071409662448812767,15575050746963803330,2180343066124258166,4911489801692697066,15137402222190789152,4909135532787653414,18060640471946621610,842277209800259869,2305878194122701614,16151280723299672064,16095313022624587810,3311994964436448401,16942577081270357021,2160955822290234348,16071409681089557736,2158229036561465026,13598224478895202121,2577119825558110572,12186171268716043760,16083776992589071316,3311351692806719889,949158209271825005,16108559058706836524,13817584526686025361,8174616431814820124,13093574579632952658,14902057921926576568,5834220864725651246,4806256554729665807,275802428085515307,4435422338595672098,13048723746405301308,8347293658848645553,11179009713930088882,4417271730630536107,8347183469164334397,16108599215202153515,12691710929652669585,8770111953866283893,12989140163773304103,15005216693751622194,13096797758869545512,13309574077906989340,14035955024819434933,15053516016245067986,3279148195257045971,15803771320712559551,12619895592171021549,2315941061449511025,191326546634519563,4550184018259506316,152562577699954521,492053461916946911,16046360658319507531,16999758116074471115,16999885722213056991,827514353166809867,14682275456848956283,13086223910725671874,13247824007681392056,3759227085574887390,729008354584411162,10109401240172793051,14784739423756240054,3034853147827261919,2306526345415044251,13021449869750649867,14533900723568724405,13556445933125127867,2157999188484055280,13574974635084885223,14534616705431186476,3209900895413844402,13590594277091416987,3013716492863650925,5971542834965844447,10113032656320208422,4907669487890033772,3311472581917400971,3311723673941674973,12989879555411461821,2157911278083748397,167738421066]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_19 : List (List Nat) := [[w0,w4,w3,w14,w11,w2,w1],[w0,w4,w3,w14,w6,w7,w1,w5],[w19,w0,w4,w3,w26,w6,w2,w5],[w0,w4,w3,w57,w2,w1,w5],[w19,w0,w4,w3,w26,w2,w5],[w0,w455,w4,w3,w6,w2,w1,w5],[w0,w4,w3,w6,w134,w2,w1,w5],[w30,w0,w4,w3,w11,w2,w1],[w30,w0,w4,w3,w6,w7,w2,w5],[w0,w456,w4,w3,w2,w1,w5],[w0,w4,w3,w11,w6,w7,w2,w1],[w0,w4,w3,w11,w6,w2,w1,w10],[w19,w0,w4,w3,w11,w6,w2,w1],[w0,w4,w3,w11,w7,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_19 : LevelN true s19_T 8 s19_d_8_19 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 882 [986887393889919460,5598778276084298722,2174039810089027838,12893165532655959003,12887945001944886713,16967310216559244269,4034871988430430187,16973129025893703403,13169857662089606171,18353387549192641476,13672574102250923789,16059483180830211773,14324442168864329150,13171256792397231283,13775399932821685966,9177292711922942670,17754792701756556468,5448118788264008658,6295563782345018156,8194096230224125557,8194201783407484500,9602893892830174810,13212283363000604789,18157238244670683000,5447988520626838455,14174152162610033307,12819700542285171621,14034546524570629300,12819696179052135602,14173607279168107241,16481403021032548533,13099200869126236337,12806180947359024308,1319002412596966120,12732873179732051719,541562558482987687,7927531896297274507,6582974170088342018,13685032720584671234,2315573545900567532,1034785530530088112,12086108113317442571,12994030526340027883,13093572449175016798,12736407004965093054,5404918117820576957,11953716714490503755,13023211319182707550,5642374513463770557,2644226177424564714,15793486081971604914,13023774270242827698,2159133792807009716,17059049814327970650,14173430086708933099,5425505004566550005,15846845149659585450,14825215270303216091,7945674369395642032,3334992383166010346,8455605423963023528,13239308258494494603,6798723352966462335,16971813816186614240,18356302783307702251,16999754560025062231,16942577720935359395,17771731806311455643,11230811899378825757,15824413153000397803,1066276473374759915,3599445707379040205,6421556666029784141,12748765623823499778,3919323832907411954,147130505528320828,14534440607276232114,11197009034934615235,17062065170895619012,3653618529978860225,13118718336220070826,14534317438553404100,4680018247200594354,7574477066579422221,12746810595062275147,12884158316380074468,14761037837474511289,14896745103235013836,3004071525708906190,12892031047137079451,4245122702317930930,13526255518531304091,2161421824510630697,2005930]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_20 : List (List Nat) := [[w0,w4,w3,w11,w2,w1,w10],[w19,w0,w4,w3,w11,w2,w1],[w0,w4,w3,w6,w7,w2,w20,w1,w5],[w0,w4,w3,w6,w2,w20,w1,w5],[w43,w0,w4,w3,w6,w7,w2,w1,w5],[w27,w0,w4,w3,w6,w7,w2,w1,w5],[w27,w0,w4,w3,w6,w2,w1,w5],[w27,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w6,w7,w10,w5],[w174,w0,w4,w3,w6,w2,w1,w5],[w0,w4,w3,w22,w6,w2,w1,w5],[w0,w4,w3,w22,w2,w1,w5],[w0,w175,w4,w3,w6,w2,w1,w5],[w0,w4,w3,w67,w6,w2,w1,w5],[w0,w4,w3,w67,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_20 : LevelN true s19_T 8 s19_d_8_20 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 1029 [11226151492671226822,11212638485374264878,13171731237392506978,12877563080382794601,13597663900616385209,14174161445942244969,11217538041392086197,13381519102602275258,17359602620609751993,11212671930279373341,12703257835305933643,3119662708030130985,13495939851314643787,13380840705609603995,13382926439636777913,13096697332940063428,14173607279168108265,13022638490301084853,13097792326011577529,16840582662044890569,13972897990821852338,14564062117651914507,11664085375852997393,13578479186358181373,810851382004731904,2158650676713336836,321730794829508858,122123985003550900,572579277176847,18225026364296136207,7492795721890864817,2157727460867002661,13604247160987796795,16098712740744122033,8866215485899666609,16986587181902138235,153381066478208181,10511153804822232555,13564538157667368631,12817222459361979153,17303075972718403062,12790629149033855773,799302120081816336,1274829949508456625,12761817820565713243,12713628466897091355,16279314098252812782,17854131627911728821,3413107658389754429,1549765505860810193,2159917883663138684,13563467677936106697,14656626779212244588,7766031371767016895,14654092300125628012,7407133632993479612,13552934225376033995,7616114102143678149,18214464278159083035,14315653084001045021,12330282701126548156,792635625200598124,11576423333910283275,2157299487598475194,17789254034642043323,337876008091875357,13668901772306483518,12379457492385904057,144744440277483691,13162084318765941215,806690501590130172,8920447219492653947,2188949579327306556,153197930239910939,4340426928188843660,14108869695417475020,14107082096230921928,10138130300455996259,12817119959129633247,7803413708933598335,13958567724478916300,7256115369010227123,1972775449695217227,14174161445942243510,1973058535553395893,4349152720633381948,14680837270130113732,7405244464642836678,16090803700061300332,13019919472172407425,13969893067385254976,147430246839502608,5842576712589658882,14758507087732104091,5827399592581202112,9294165050820590321,512843794310101007,13599946944375995574,5072208897611641015,2742412630280717547,13670357494523765452,17108267732056471261,14656982033843915995,13320463614167044319,4529326943144303485,13668907328798645094,15811490569756810087,13122188307121091046,13672011187107556528,15788320354293560940,13104168538461658548,13816400422803062205,16635130913004174783,230059442]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_21 : List (List Nat) := [[w0,w4,w3,w6,w2,w50,w1],[w0,w73,w4,w3,w7,w2,w1,w5],[w0,w73,w4,w3,w2,w1,w10,w5],[w19,w0,w73,w4,w3,w2,w1,w5],[w0,w4,w457,w3,w2,w1,w5],[w21,w0,w4,w3,w7,w2,w20,w1,w5],[w43,w21,w0,w4,w3,w7,w2,w1,w5],[w21,w0,w4,w3,w7,w10,w5],[w21,w0,w4,w3,w2,w50,w1],[w0,w4,w208,w102,w3,w2,w1,w5],[w458,w0,w4,w42,w3,w2,w1,w5],[w143,w0,w4,w3,w2,w1,w5],[w0,w459,w4,w3,w2,w1,w5],[w0,w4,w3,w92,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_21 : LevelN true s19_T 8 s19_d_8_21 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 793 [9358199169334905088,6956935611636711452,8205435379206509280,924047578099519489,15639190385099538541,10095770427676454300,14729786448687460571,15045638735019420587,10117548107353215180,7432961106578376198,3545832305256502801,10039000436762194235,5520194521810033499,5425610097389931340,16594423174188376166,4329667226499269570,13093574579632951612,12804773542318793656,12901518166117987889,12818999311578932016,6573948306051965028,12948892046111486795,460709337832141616,14033750802798195275,1953244113555296610,13455265542138345653,3122491950787617252,12982500223907783998,16335089241187070386,6319308608197801910,8482401769438414203,13257330355196180315,1521660206783340123,3373126237465679440,16961096152652838079,6637733070235178246,7404733721229391382,7040845194041844069,7380589579829947182,16090225740919692747,14681291389555242433,7404444927642291037,121626876900466798,10019296044681050886,651612409375228096,3240704496777128350,824360435823043040,3097013331138423,13220645647251083383,8151085936689066520,826858063038749525,3141462022391117579,10513422464684480811,8174448359376975729,10884087625654426481,8878925505848942153,13194268690277413043,8698521766438073713,16374608548736251835,17572218493387185777,4491750557070933456,8626376206049130215,6365934510259943195,13225789761957443451,2184774390157671291,424778733411259872,10096499151596806942,7905976915591183863,13144241177816055222,4013651987707670073,13704650595450952654,4873653127811873323,8049827659495716275,6642358404108753915,23654]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_22 : List (List Nat) := [[w0,w460,w4,w3,w2,w1,w5],[w0,w25,w98,w3,w2,w1,w5],[w24,w461,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w2,w462,w1,w5],[w0,w91,w4,w3,w2,w1,w99,w5],[w0,w463,w4,w3,w2,w1,w5],[w0,w4,w3,w2,w464,w1,w5],[w465,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w2,w466,w1,w5],[w467,w0,w4,w3,w2,w1,w5],[w24,w0,w209,w4,w3,w2,w1,w5],[w24,w468,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_22 : LevelN true s19_T 8 s19_d_8_22 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 753 [7932496409127242625,12923982599041626443,3762672874334419761,13092721348293276443,13813872341785163186,12817540300536070068,10570706211419802388,1302123163158842923,12912800020595597842,3124138437077845063,11400550312452547630,12078973381406667233,2411529335931576865,97771954938004530,13077233389301402636,12370143197215150513,1742356369884388921,3762116350413576215,11753051637816705883,13092722447830136803,3869536773862199730,16265629328461246747,8102102933687100081,3603779869915956235,13093999383846542219,12685527474723576581,5862045842733207778,13265154245369442993,3581288688397968244,4195727245244216155,804810742492775291,13495892988113132331,1211437218359111606,16527772345181804062,13195073982341244274,13195078379996148849,13050870873215171191,8495328581617277781,13526405038157969179,2165026338765273979,4013697220463591908,1977563297749185291,13189765364058208087,2176334538902862715,2169015239350624999,5899819376602674656,6188024002530817822,16797150863531947806,16538725641541197313,13218547984753957749,844420512623590331,6570949224868970782,3581236054730683827,3124145411836982139,12761841639653845787,11391261225333685019,1288921214507725539,13437183942229193374,12761146576102240812,8871591654355640840,12950429833354378154,13442016944633654162,4289881751309492499,10020759570481395771,7726923015794659643,8875243753285761899,13347327142702447530,266751490293209786]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_23 : List (List Nat) := [[w0,w469,w4,w3,w2,w1,w5],[w24,w470,w0,w4,w3,w2,w1,w5],[w0,w4,w471,w3,w2,w1,w5],[w472,w0,w4,w3,w2,w1,w5],[w101,w0,w4,w3,w7,w2,w1,w5],[w0,w4,w3,w7,w20,w10,w5],[w0,w4,w3,w7,w2,w41,w1],[w0,w4,w3,w2,w41,w20,w1],[w0,w4,w261,w3,w7,w2,w1,w5],[w43,w0,w4,w3,w7,w10,w5],[w147,w0,w4,w3,w7,w2,w1,w5],[w0,w4,w3,w7,w49,w10,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_23 : LevelN true s19_T 8 s19_d_8_23 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 755 [16767997894797212330,3117251989057773171,6162478267441515019,8914747418813664907,10024539889183209467,2200956583173565214,11064070541594049146,10642071662567339895,10379684441149356953,1970248591418274489,13374207348162860315,5901779646958615443,16160915974780282686,13233730178751929937,8194171378838557783,13257330355196180251,2163387113065225819,12905962704773478022,8878199444788677425,804766830369114923,7761526478392211379,6637854929567332091,6132185302530385438,12184952378120465249,6596455902910044545,4256354284462639963,11228231623201616823,266750446286248474,16506226439083908881,13824394937591889426,16240355539091148276,12808740581040999922,2158035433816397145,1538456193594417596,16220577935099056469,13452562912868432305,8205450868000550426,11767330514911501812,2205389538220642561,11177399575613903585,1995546607683494174,13178038413646994254,8782052746710838905,8751021972875390576,3319969961799248174,8581458556150068999,16999700013620991249,13744630594347996205,15299872612017722076,13312276676576654674,12370151824338654648,7710428511721468827,1537154484909707627,16073652807831510801,1950363296973525828,16220869308265140657,7430367507402282325,6572123342972891615,13970480856108753182,7302144873259684321,8886458696855083537,11208152546379149749,13740800367486806955,1887353603063759550,2216297756054982430,14302427331188315550,6133449561321053783,2216297880785868113,16507189437317683998,12797841533786856978,65121050]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_24 : List (List Nat) := [[w145,w0,w4,w3,w2,w1,w5],[w0,w4,w120,w3,w7,w2,w1,w5],[w32,w0,w4,w3,w7,w10,w5],[w31,w0,w4,w3,w7,w5],[w0,w473,w4,w3,w2,w1,w5],[w474,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_24 : LevelN true s19_T 8 s19_d_8_24 := levelStep_fast (nl := 315) (nx := s19_x_7) (decHints s19_P 335 [4195727246983725540,8698516980672976763,13257325956344166235,16017587804064496511,10561607524184627683,6057645053877930769,4688600433255208524,16956529446252571461,13382646084700703627,10511960610868673210,6149632289148049698,5862755502916497681,12329363609771684113,6133451760076317025,16221492957161018645,1852915817039339105,3362797058491265435,16074630308318728671,2209893410894977843,17780738729870651871,12330382898235818829,16662939985052871262,11579515689818436281,8897038848582859399,8482384177278972343,13257330355196114779,16149373809532284587,8878923306288815685,8194048238357291939,13506496885928954741,8206471440929357751,26460716344927390]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8 : List (List Nat) := ((((s19_d_8_0 ++ (s19_d_8_1 ++ s19_d_8_2)) ++ (s19_d_8_3 ++ (s19_d_8_4 ++ s19_d_8_5))) ++ ((s19_d_8_6 ++ (s19_d_8_7 ++ s19_d_8_8)) ++ (s19_d_8_9 ++ (s19_d_8_10 ++ s19_d_8_11)))) ++ (((s19_d_8_12 ++ (s19_d_8_13 ++ s19_d_8_14)) ++ (s19_d_8_15 ++ (s19_d_8_16 ++ s19_d_8_17))) ++ ((s19_d_8_18 ++ (s19_d_8_19 ++ s19_d_8_20)) ++ ((s19_d_8_21 ++ s19_d_8_22) ++ (s19_d_8_23 ++ s19_d_8_24)))))
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_8_0 (LevelN_append s19_l_8_1 s19_l_8_2)) (LevelN_append s19_l_8_3 (LevelN_append s19_l_8_4 s19_l_8_5))) (LevelN_append (LevelN_append s19_l_8_6 (LevelN_append s19_l_8_7 s19_l_8_8)) (LevelN_append s19_l_8_9 (LevelN_append s19_l_8_10 s19_l_8_11)))) (LevelN_append (LevelN_append (LevelN_append s19_l_8_12 (LevelN_append s19_l_8_13 s19_l_8_14)) (LevelN_append s19_l_8_15 (LevelN_append s19_l_8_16 s19_l_8_17))) (LevelN_append (LevelN_append s19_l_8_18 (LevelN_append s19_l_8_19 s19_l_8_20)) (LevelN_append (LevelN_append s19_l_8_21 s19_l_8_22) (LevelN_append s19_l_8_23 s19_l_8_24)))))
def s19_x_8 := toC16 s19_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_8 : 339 = s19_d_8.length := by decide +kernel
def s19_d_9_0 : List (List Nat) := [[w0,w4,w69,w3,w2,w1,w5],[w0,w4,w48,w2,w1,w5],[w83,w0,w3,w2,w1,w5],[w176,w0,w4,w3,w2,w1,w5],[w54,w0,w4,w45,w3,w2,w1,w5],[w56,w88,w0,w4,w3,w2,w1,w5],[w54,w0,w4,w3,w7,w2,w1,w5],[w54,w0,w4,w3,w2,w1,w10,w5],[w19,w54,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_0 : LevelN true s19_T 9 s19_d_9_0 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 724 [4917982770374983656,4920712416918692319,12731930915022064655,4734439092643147959,13504963066402736964,11419927352582077291,7772682933713237535,18065061671785719902,2611519259556862285,16136674816189130426,16779861487352460017,16078694197027792829,6075555314900841969,8870819247173602132,10040130348170905723,13505164348798778219,3688199956968001512,6277830682175499057,8900013028221545301,3711955328040119096,14068675874500344699,12804495888927634339,1021010956455686578,13453020305790112991,4483386446974280594,12911419605495560507,3652489543112406064,7724581496865108275,10511856945851283123,9825509938604620603,3869536823531221683,12934587414734878851,1021045230544597810,13164270970087727793,4841566597553501874,3548327091893451791,4085709573158809907,16369228055119596595,3129494729262112802,153124724297187299,16356567930031620833,1262557538084176353,12777087151502382065,1563130707286498065,13914347872183193995,14311894361365310996,16231266712827284580,12768033779547380837,16213224472987000338,16208755231672414468,2035613003971391201,12804038405258201886,1779383913799555857,10727445744078665137,9347240481485494301,12329361616540659985,108369579211821505,4686858214856090081,1288523534373753009,1288525034694579054,12784329567965679377,12782043750035296278,9295712761714662165,1346911687211749553,12784429688061767979,16234119928089608470,16094772287060065777,1232598377893795907,1264127971889295701,18308453109349423793,13963909691062138370,16256899664108722625,12]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_1 : List (List Nat) := [[w0,w4,w12,w3,w17,w2,w1,w5],[w0,w4,w12,w3,w2,w28,w1,w5],[w13,w0,w4,w12,w3,w2,w1,w5],[w0,w4,w17,w6,w2,w1,w5],[w21,w0,w12,w3,w2,w1,w5],[w0,w4,w3,w59,w2,w1,w5],[w37,w0,w4,w3,w2,w1,w5],[w0,w4,w35,w12,w3,w2,w1,w5],[w0,w4,w35,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_1 : LevelN true s19_T 9 s19_d_9_1 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 851 [9815739692371948520,2177640414562430599,12917180435727790367,8877472736968193072,8866241536203137915,8881955674935411467,3717173880627000187,3694655882490031603,3107038845351779947,17357641251439334367,7722313389848627789,5777545682045910878,16751287834134470251,13208504655120140406,2162981748504726384,3409761030628646507,8122056226922503025,8192523497643919115,6803662604747895892,2203024615317664233,17806787753674284651,7743578308884262957,5147816166846545183,8120189623754781812,1948681449963107355,8608780458252220215,16743938731600738077,648727834688718963,5901852376584579982,1510771973942614901,16624450191247218551,12903361774986403345,3073894386911130290,11581582185909461024,12910468492171059386,9275342838499060530,9156926968271972522,2449995636567679485,806338637855424688,265777379071276043,8882021725001461819,18006309691327726403,4251418797626908561,4749642018236071995,8102664515461804255,17673425267607987312,10024522052062524588,16454846012675134175,13041293419673795505,293542898484356603,11581582210605645858,12269002454695414696,6603889669427667386,4304029126076639418,10644604699819287364,3761689082344958267,3360581027317953588,3311922356458299043,17623627376459233649,4663338924937241763,8246784878970811565,16466298542524493936,4919587874330764340,16077055847476834093,7721054324717908164,3335694958429746176,4921788175615282719,3291184591655879917,2449960533987876780,6363785859216745456,5849988149633217291,15825699658412998485,9519299276624883181,5599290745711575875,8888516147319592155,13081643780037497924,3833097350796409691,16562901134590473179,15800613154528046578,30]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_2 : List (List Nat) := [[w262,w0,w4,w12,w3,w2,w1,w5],[w210,w0,w4,w3,w2,w1,w5],[w0,w4,w12,w3,w2,w181,w1,w5],[w24,w0,w4,w12,w3,w2,w1,w5],[w0,w4,w12,w3,w7,w2,w1,w5],[w0,w4,w12,w3,w2,w1,w10,w5],[w19,w0,w4,w12,w3,w2,w1,w5],[w0,w4,w109,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_2 : LevelN true s19_T 9 s19_d_9_2 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 929 [5206359639870977922,2095831388855208776,2307044246901496513,3768173963193528939,8102106740947055134,12989564692944139492,6582930172821980237,13705650776759448292,2305880397391720945,11862686301553336322,6603889669306977188,13527401162931415226,521137389781819874,11431792482830952199,12962251638654567909,16336855561754324530,13705273058132437888,11780130420752073483,3833041687307334563,1959940066741121715,3688785892706829083,12912583071059587995,17490075754906619442,12686124604141027885,4268166368130676402,3509290245875794617,11764584904506684468,16369242987352470340,14721687613380551345,3112035081802944043,4292978533643498467,4014871518703948729,1959544484013974330,15795036157998658387,3282616922304887475,12950544603604069804,284059155743642003,1111851550241201841,6043807936890801936,4702051910949139662,14038024346292392113,16999764785430966548,18224878014924057596,1553482472956178221,1538594094182489807,17666806716595826971,17391521567746481925,13146253104336559089,15690183417145262329,15065335368994959666,67571496501976754,15765625776350064863,15762881729862742274,67885686443848433,16578138428985640433,9327384605195386642,16085838695173833073,1253708666530393939,13962924708104025675,15416892995295460449,6539702863804549948,12433063473329572637,13914745440600506991,11214232092978295226,1273563479510133532,3542947161799990700,12401241137325288364,12442349289636310813,2024872441264849180,1733910809336152513,13021054735176177431,12773504993514576656,3313561769613286213,15074061086160138706,15690570559889280497,3310178283766068913,8282452089658610146,5409132946792518337,5416730791518658348,11284977552068390161,7274099957783342155,5967745711120145452,2095775922421391133,14535210427775540059,15065343065436310201,1007057830006559186,1356105488165622135,16434196347874820508,11836598098308031649,10035218111495749812,18116779995410679220,11791448173005503339,3312273783467744875,6187795]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_3 : List (List Nat) := [[w0,w4,w475,w3,w2,w1,w5],[w75,w0,w4,w3,w2,w77,w1,w5],[w75,w476,w0,w4,w3,w2,w1,w5],[w75,w0,w4,w3,w7,w2,w1,w5],[w75,w0,w4,w3,w2,w1,w10,w5],[w19,w75,w0,w4,w3,w2,w1,w5],[w0,w4,w51,w3,w2,w1,w5],[w0,w94,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_3 : LevelN true s19_T 9 s19_d_9_3 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 752 [3765490067579129832,16623916540919829556,6163325304294439761,13167318839980676533,17515376755030865599,3883987326269596461,12910466303273405214,4050190835576941394,3653406350835299128,12758182145910277087,13034299931798188258,16300835167715603250,8878758910105435702,1381318907083076515,3617289021647086110,12935608195177952107,3765915527512579890,12910466303273405214,16336010619043654482,1021006763587190192,3689072832902015915,12913987971911982648,3689911403917947698,2536418629989610347,2441235763807380382,17371721943160709470,9305546862389987085,5844284394714796417,12759132144603437233,10484939026022378266,2291996652218716545,13839383615943815467,11635922751298007489,10727856825711969761,16227578940102481585,6980317056049934351,12793342332205995289,12806293507177274133,1276838602097145873,16270236693534808753,15338330013284012422,14056492211716889780,8870428467107074529,16227578938167959969,9633640967050465311,9301544406321434904,3544661764217575448,5627161567179772593,3312698152547954969,17371704351276655011,12777023380630095373,1923337804925983512,15405091787766350251,11248897427183616208,16487143605820573153,3967095695705686770,8876034123240709755,827267581738607726,10035218111495751803,13041100383594431924,10351230447148317519,9584258150511619577,5706970734901267957,12949350487732381626,5815587732909323197,13236562782784803924,6581365807391672241,13525993444366571701,4446138305995493863,4268246270178997051,219]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_4 : List (List Nat) := [[w18,w52,w0,w4,w3,w2,w1,w5],[w18,w0,w4,w3,w2,w28,w1,w5],[w18,w13,w0,w4,w3,w2,w1,w5],[w18,w0,w3,w6,w2,w1,w5],[w18,w0,w4,w45,w3,w2,w1,w5],[w56,w52,w0,w4,w3,w2,w1,w5],[w18,w0,w4,w3,w7,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_4 : LevelN true s19_T 9 s19_d_9_4 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 781 [3967094213609762995,16733260184831107251,4196936899286498097,17357643381743269811,16072831794506574141,4841566976891860452,3713359389176118319,3689771029115384675,4504594160983945951,17429808548803993219,2191949212063228852,7738360595384564591,8752597954736978014,4464605565363009397,13194169525258467129,8609036267779371440,16751288753118214001,13208504654314834042,10655363270841928560,3130971412004281866,1767696299166185271,13220180564123740958,8783909606246496116,1948776271868638475,8752589644082005787,8582578522985691511,7730778368422410069,5153231190772709470,3975397227312647031,12983305392518297736,8685321522699066987,6814481392904177896,4661425616759889515,11388243409173700107,13277881342394163891,1011935703407864098,3653311219481916083,3117251989989501739,10364751208814654507,16398214900954181116,17522152340716729009,8897761611955251773,12877246517793666995,3124387820722041521,12878800572230459150,4050768229632807610,12959375397035305278,3689204970651061040,3941550264937558859,17784989682563744619,3113596708422850256,8877539576677809651,3114254722097752955,4194720283844901683,17357643381743269811,12877674672228104765,3761685134843249334,12937502194417263371,3513665548413262645,3654921365408673328,16090319535330100222,17887722420959254128,1301739353034507462,6135240459012932063,6564196937830084950,12351885706609866161,13624727067647089078,7413331262397593329,7261147185889542385,5479491727426404619,15056068239365116260,1283792787618212627,8133427335552433423,15057329380170389098,17650933019788602128,6215201563481265]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_5 : List (List Nat) := [[w18,w0,w4,w3,w2,w1,w10,w5],[w19,w18,w0,w4,w3,w2,w1,w5],[w0,w4,w264,w3,w2,w1,w5],[w87,w0,w4,w3,w2,w1,w5],[w82,w0,w4,w3,w2,w1],[w58,w0,w8,w4,w3,w2,w1,w5],[w58,w0,w4,w3,w6,w2,w1,w5],[w21,w58,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_5 : LevelN true s19_T 9 s19_d_9_5 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 899 [6959151480025754726,13138718725703650150,819855842004261656,7089142660901575457,7688148903785112543,14335294001682735382,2022610400913229537,7354771890183696230,7357787108661084427,3542946855045608977,17650933045648974518,5409135490116968801,12810120811194882502,17459131234836484118,1202659795814167002,7211471414347896600,12769027317507502347,7740363517976777924,13022812390305679025,1818878881513411028,7039437471272449206,13153689991243729765,5409187549204363716,16241089942456570187,13021816325949626822,7622841870018023780,5425449193423576335,7257012127683812508,4683717334808664513,16624170466349957918,1965055653592726337,4925607259192705460,13505164348798778219,14243849772734829365,6076570537134778042,6379484500163278091,7762916628818631509,17316314983931014139,16118416025969463325,1780423511319597491,6137067041072789681,10029043471583615157,12672722444908781163,17559353793832770802,903986840630124412,16103533022382361356,10055143841051572997,12502194903143091212,12468406343490523407,12829352516708731659,1221038482150040503,14208277447411282191,1220583534458106368,15024026982034058736,2307573640549506570,13137037649773846560,12470496895289400065,12712261729842127583,144717380943327789,13347424343924277762,7138032850516851603,4765003990014362144,12259496515989546020,4909630040716288674,16078596335932179586,15361200133687618672,16291259223265833698,2478653399963435658,12695615411974824588,2457599063871077155,16290120580455340827,2789612898478005746,9273015162066488258,3606040845125104568,15253832928857194632,6030795007031517738,2035050559720108976,12948476778559243184,809245107549244163,34686991852876299,3311187729395170080,266365435101970661,4251462920064331835,144678392069882370,144680352921828158,7426156648600378882,2336497886991]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_6 : List (List Nat) := [[w58,w0,w79,w4,w3,w2,w1,w5],[w58,w0,w4,w3,w2,w1,w99,w5],[w56,w58,w0,w4,w3,w2,w1,w5],[w24,w265,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w2,w28,w1,w63,w5],[w13,w0,w4,w3,w2,w1,w63,w5],[w0,w8,w4,w3,w2,w28,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_6 : LevelN true s19_T 9 s19_d_9_6 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 842 [16100614604131403362,841338246707686906,16082929331707359243,17857027336486768,2308289814059911968,1004316051716927711,17802149335520899319,2738190781558476928,12514660124408684550,12776720998985871419,482125962341128961,1306609049538506859,1854833362642936336,2306441272658889137,12836424704347726338,1306926465490821296,10025675938000414898,2717273835730588383,13970736887973971384,16304770018918015168,16293428075449213463,2572366861403577880,12849362533192163614,7721058593757338401,1013836655653924898,72347901634130267,16074385262750912776,2460392219494121600,12686967531685457936,2355577236635992352,1779484815963335443,868088621718418011,152561713156260034,2585101507940646914,1288049156058783776,2449995588754874462,12858585138317534128,4288474145982397347,1005343108858361902,13309189478849330100,12746234452375745971,4265949757739283382,13419499524069700531,4259027813821298611,9286206082680306459,16409625806855332785,15825151955601937904,12789725528980183825,9834709702710007267,530863904042466951,2191848834927035111,3348834143759331817,9184372228563789497,2191875818867071858,6590837131086629751,1977784883639531355,13308619976858868571,9648594010728265393,7730197823063223176,8606510212829444190,13094067171268065145,13075483397583231861,8481884973206452056,7964491171780212507,209144282914257031,16625370598619029099,1978612643557482001,13199605791908606391,17325488909508025846,16170139760893903389,12704684242879156271,12803927371077913344,281497019809793,5733610550897672347,4614786644171255296,11563844921212657712,445295514117343152,5404331041331479014,279295688301081312]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_7 : List (List Nat) := [[w0,w4,w3,w6,w2,w28,w1,w5],[w21,w0,w4,w3,w2,w28,w1,w5],[w177,w0,w4,w3,w2,w1,w5],[w0,w25,w4,w3,w2,w1,w63,w5],[w0,w4,w3,w2,w28,w1,w99,w5],[w56,w0,w4,w3,w2,w28,w1,w5],[w24,w0,w4,w3,w2,w1,w63,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_7 : LevelN true s19_T 9 s19_d_9_7 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 864 [8107042416702261504,16071306524884103298,22400213493271664,288424028184062240,13347425610975166475,13347431896936643475,5916429954102338051,1953225622860451724,8277414647346346176,3814719451038820798,30236347074746864,17924363928455397922,13874472011419363373,652785276637543624,16177053490001092748,794042765179947202,1953166965299413168,2726789105332272,649642076182851691,13357117945830968110,554119204436982675,6934186644794481162,337770282061324318,9961405057264832302,11862686523219971578,1953297491711167396,13527327541301721770,11665092395598004154,13347424312848305966,16335085477703688682,2207502293579983537,8106513050633969323,15267182965908598912,6557393948355657738,12745853218098360411,13092158023181273856,12712254438243237893,288423939288423942,2139738423381999627,3470871256504778161,1946967919537554096,6774736415067582544,2585254937049631695,2315149344922279968,144728745765701664,1154048161502396930,229140285243920896,1810773803038486571,5972092102275465951,626284160097788338,12712237955855790427,12761800247003428273,13889383551393968385,12856404746203693312,16086303745289748486,121626898378785251,6557717901995956997,72149256961530651,503841986540759808,2162077483026890763,2166988091645166049,2159673796482568928,39131299663163603,54254304997088752,12698888398846835518,1418875617271815677,13093008315845941649,6583079146302453949,3882063072421698473,10642171618085023897,12948897019152492859,15787383860529181629,15842275748979389161,4445819437368204049,13337851456600126393,8906598054165560211,10500515133025606569,13334661052252101397,13336317372197868467,15091100277658]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_8 : List (List Nat) := [[w0,w4,w3,w68,w2,w1,w5],[w0,w4,w3,w2,w36,w1],[w0,w4,w477,w3,w2,w1,w5],[w0,w4,w3,w110,w2,w1,w5],[w39,w0,w8,w4,w3,w2,w1,w5],[w39,w0,w4,w3,w6,w2,w1,w5],[w39,w21,w0,w4,w3,w2,w1,w5],[w39,w0,w25,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_8 : LevelN true s19_T 9 s19_d_9_8 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 772 [17412391643166873329,16538669247006882109,17429143750257747953,6328647174586224501,10583210996824098059,6509870927044303696,16552245260611593595,6594872606974927041,12740596259744757176,16551257237540810959,4464957563604170417,16983603869841845173,17758501931633735345,16264983012418609019,2158244191114750897,17432222365717487587,16090866623465849693,1152501404022191250,4748680656238948836,12978042925473875067,13814435300415747137,7718706996768587702,16725906252304898846,16108237456563630287,2185460458659207907,8888513249980128859,9836396712891114917,7762916147189193563,7727714871143001083,828680974582569790,5406654376992367800,12829352516708731659,2759381830684812215,443079959416534198,9251552471305619456,2314885538337458251,4268055669562690336,987608837417271842,5406770045099133835,6481720159364646576,2162292978738144176,153187892984517561,12817809825947721291,8872285545076900384,9404214740695296546,13343587501034587170,2792834984814625314,16315589445265392638,4261443392130118579,10024486251252605534,2932506754348164767,2480193815368408866,9275169902607158124,12732714650378124091,4770502916873861920,13414599840091911088,13779672520258693043,12718165601696230920,12691747054062418691,4290538135465497523,481950068689449051,2315888163282989163,3315970802274279456,144680345704456763,2314369731020077854,828842602790002690,597715085664773304,793799157135117131,12777333034901523250,770866652514425633,2441033495938533376,338298060295643168,5420930651130958126,5429940035824788060,2326960987246473355,2162292979258171936,153204924989772251,146031116769]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_9 : List (List Nat) := [[w39,w0,w4,w3,w2,w77,w1,w5],[w39,w179,w0,w4,w3,w2,w1,w5],[w39,w24,w0,w4,w3,w2,w1,w5],[w13,w0,w4,w122,w3,w2,w1,w5],[w0,w4,w122,w3,w2,w1,w5],[w13,w478,w0,w4,w3,w2,w1,w5],[w66,w0,w4,w3,w2,w1,w5],[w13,w0,w4,w3,w2,w1,w172,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_9 : LevelN true s19_T 9 s19_d_9_9 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 841 [12840337737439556066,5916359585248193314,2890046638819279490,3076558956950380322,16291176275635921579,4264387412825530903,10033494270636073441,12851966164748550623,1981652171966063144,12756472477272445208,793799157135516081,2427812045259977010,3011197861384475,4256188281231835400,410261882350080944,2019495456547582299,2162044618464567776,144429790169017857,2314304996828585474,17357920421500035074,4299313921077558169,4263566565472676638,13059167040571063163,15797285348581814707,13262603559279201851,5420965824120455907,4277077740300807739,7726887294556912475,1286725729714896443,16407033713030978523,4917456170718535189,6004795105036227845,24013700387393854,123708370242203767,8102099357323384583,437622356706645,72066741061769305,2184253174053863680,3333191894936066329,2175718574483064895,16453307699921310213,4734554773335066554,4919536472126948379,3833508540690969787,6125493649646359902,5643099052981638464,6130900011670918443,9231096894166750469,6413133513863726421,281510707272536,8103946083206103041,8102099219316672263,1809978521856106608,1005800115884122137,6319970108904092968,13095157866887338586,6311679459300080479,10424127178233776926,16767434804720873957,5860624074024196353,5860679916971184469,6149860270163057518,6311679459125675276,1276631367877218606,16541910480498727800,5034760505173016833,10455548064321314316,6363111941692645145,16145686475478238491,112290577]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_10 : List (List Nat) := [[w13,w0,w108,w4,w3,w2,w1,w5],[w29,w0,w4,w3,w2,w1,w5],[w13,w84,w0,w4,w3,w2,w1,w5],[w13,w0,w8,w4,w3,w2,w1,w5],[w13,w0,w4,w3,w6,w2,w1,w5],[w21,w13,w0,w4,w3,w2,w1,w5],[w13,w0,w79,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_10 : LevelN true s19_T 9 s19_d_9_10 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 808 [1537158304161419605,1505633724074890581,8078182374107583829,8176026819417962864,11024831520367380231,5887642154130546097,482284742696260952,2186792009104219905,10383358033892741136,6582098820896122121,5815630656664262069,1970358199033111931,13113351085653250485,17356618629272810847,17680731773565394712,13951052894589769067,16106312590428191225,11284766198771638003,14535562516960222108,1005118052797888969,1978640817491905336,13308619976858868571,10914200429763463041,6582986721238488951,9765465048070190519,10914358759437830007,9608273361265981271,16749987045113228168,16624449916371863221,795819783259627025,795730104110739456,722739826574753968,1319416855821066,506662690866438879,121626898390189758,3838253358710789,11376154201828012139,7928078027973582942,12685237190657084556,1320820574374202007,12889052896033001540,12392392156175347185,16071837302039953516,10379795344295857264,582644543170554112,10088675178150561831,15755237155572770,5621057492559172242,153187892984517561,7052445819753670076,11181859628265953779,16079736108555312624,14684210610648300656,50959065982968328,577959389605593859,363789773762463495,16068844570053554203,810092337752444676,12727348997101994048,3310146048240103431,11088033670579085498,1089312253973608763,3108705388662631,795730104114949616,193707607847076016,12707760328465723435,9223385234215570181,5619331714006417520,12689766063212068881,12682215775373971457,12762556893149293318,6773942833669806525]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_11 : List (List Nat) := [[w13,w0,w4,w3,w2,w1,w99,w5],[w56,w13,w0,w4,w3,w2,w1,w5],[w24,w84,w0,w4,w3,w2,w1,w5],[w0,w4,w9,w3,w2,w1,w5],[w104,w0,w4,w3,w2,w1,w5],[w0,w8,w6,w2,w1,w5],[w0,w8,w4,w3,w7,w2,w1,w5],[w0,w8,w4,w3,w2,w1,w10,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_11 : LevelN true s19_T 9 s19_d_9_11 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 830 [1369288076719489296,6564190117556301867,6582875420785055152,12752837283231259472,144711127685663757,2812533289659797538,1153486662210029320,16221404316818346496,153135778796540566,153152164904194785,1885023028388398,6561289317531366747,578438808170661296,1946972309597511486,7712044926233805232,12695659461432357856,409980402505100034,15996997034192711771,2163382715003764225,17423048770557182433,10055354455760256045,1004368153810540603,16097586850629345112,1779970344811693440,7726780080895769435,3543098970035809083,10932956115806368057,15821395857778481941,16806188877536271033,4313203468253500338,1286784518554508091,11066386319131384795,1290628273870049595,834207965622024478,17591587296165919598,8277458951408377616,570251218541023479,828909412550437367,16698750050378939150,8446252575933102976,7795156398811307803,628071034044921739,18007568033929738171,16102371936996120349,18347384411929905858,13282619922100801769,16695038095882563808,5827859917405925808,18112269936443611989,16509768652962881461,7906722117710482673,17679979505539661238,12735535903576266525,5364313882584620528,18055739068636981492,17699031284302667575,1941245717596072493,16087371200310779403,8645520739260121298,13801279680651702516,17636489676009057791,7261146530580289309,14920692814650866891,1081724900995096320,2014433608851322467,14179134886000361695,14177530687686757556,14177526289468088084,10044541978691331412,13158225861645065035,17005527067451108202,820864643907761350,14636246573108847692,7407207284540636283,14656625634584546251,16077393483167829579,13021738168631035520,2158937584465296996,5412871471404291687,13179228394804540958,17682851093324129644,6585869825144690461,6968770035156224870,17754908383923777974,12819121864171747357,5047238174014081020,7473343680521483750,5448905307147943530,48628710]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_12 : List (List Nat) := [[w19,w0,w8,w4,w3,w2,w1,w5],[w16,w0,w4,w3,w6,w2,w1,w5],[w15,w0,w4,w3,w6,w2,w1,w5],[w15,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w14,w6,w2,w1,w5],[w0,w4,w3,w14,w2,w1,w5],[w30,w0,w4,w3,w6,w2,w1,w5],[w148,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_12 : LevelN true s19_T 9 s19_d_9_12 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 872 [6584560945067986507,13022301117559298827,12733377139574158517,13423958676551781188,13143276448800000932,339096413099308548,5437848011859088095,6655417982735764321,7362905114461540299,1966777149996447307,13022358799994959387,13162725071104203621,1030039807458167658,13145077015053120230,5412870337574659260,4903045899789578726,13405820996312923003,8897769310415534759,2461430648566314020,3310746523895759327,16444307086399365853,16081828012334810242,16476170722480104370,4951740726764675119,16434836725650703380,7740355612202098465,9358453766204022596,804770243912019455,4182515533272822795,8908314378545822587,155585440612647972,2314888055756923615,4774764082872197152,17302867529443582558,18324741869459753773,4918091181292407298,4919024666569663199,16440704831829676511,16084920479071133473,2452459446003954833,13005067699628286464,6305896688200680119,13212198699643138482,13479194498604436261,7345988824137327659,17809403559923021607,12982552004335262509,11764163274540854082,17767227898871391139,2359373800411199773,2535142529469390850,18141109055011757554,656948184821396551,17488073231408729122,3333894783245642541,13469782374120666123,13737285133352438695,13339094491716077764,1093801639594987999,1004833098048860895,2158038462186786680,11664282483112035577,18141703817793445440,14263708765387495965,9286178855687078443,16093705258868687543,16094900655836648353,17139428244349369442,13077118189891214317,4806514274782772033,11652232400049714219,11791448172719154443,13081643780037497924,3310961268998142811,2159126522348299647,13005059491378252634,8908324622160235335,5443845261963773636,7803405849503689836,3360444965920748002,2472231630848016707,4908403259161585279,13737281028390067706,6576500396276338100,4666989383091741787,5443196045322404036,2471294369901866059,16466361566291592267,10035625648745432226,13494186703446100916,17499618045023347899,6798723352801469981,14361307]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_13 : List (List Nat) := [[w0,w4,w3,w11,w6,w2,w1],[w0,w4,w3,w11,w2,w1],[w0,w4,w3,w6,w7,w2,w1,w5],[w0,w4,w3,w6,w2,w1,w10,w5],[w19,w0,w4,w3,w6,w2,w1,w5],[w0,w73,w4,w3,w2,w1,w5],[w0,w4,w211,w3,w2,w1,w5],[w21,w0,w4,w3,w7,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_13 : LevelN true s19_T 9 s19_d_9_13 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 919 [2158383257872413412,17452840714377553096,12334781071382181405,11826065730358999620,17465240505933913764,11664114544063607392,17500781765678023744,12258222349267977283,13831363464787632607,2157764853374301250,3313734365337460641,4301746308928167894,4806514267764012196,13419102061323858987,2161342853993592299,16518639060567449594,17011220385981484267,18352687579865014268,14308462927541300133,12816992879925911339,15837128867251731490,14973567423311431366,18179990372279960771,5670230688709430318,16955185412740803404,8934031484324211532,18225219619667299052,18225219886847425772,4705898065542757612,6565669136703402463,16957488688013792491,6823430331234749467,14249029374496137069,14955305765224193526,13744319619566018035,7826107900031204554,13559430348987599886,2159133827422698738,13586441487707303019,4464129826242743692,15960561142304488693,4332042686526520500,8727400560263941759,7812702240896738956,7838429249611918434,3371901480263380166,6968969362583892710,7407100205361138532,7817065175492316107,7834693990836774523,14212264630559493302,14462120208350099638,13000117372538527222,5099266765212115377,13180380217885188044,10118633147675167850,14297915912059215724,7371104427494500040,14000403036425209419,13020588685063298550,14390320999521010864,13170131386436832165,7807911021398045381,7812883602626305947,14174733166493086671,17730509327975386918,12880404744451588413,17708393561723816180,14654480226321373757,10141131222698549010,5462140993714044044,13024339050499919179,16479450258585347524,14174153767066326472,1958040842966185413,10027860466000993164,13093869251326157279,16112694321993003717,14608195963181121441,14467469401156667826,16190973617598938054,13203273963376077366,828864701897142387,3581297953652507403,10031120949412320027,18305930992654433203,16114903814882173696,4463280398459076273,3099518537118756913,6162362580125166404,15842509199212093051,1971939730681279199,4991204342636852548,13237252770239300276,16695045792581400496,6608341228467213648,13107091729165563387,16941966484844625085,13131636578383611078,13884891646313368400,13138719069384889652,7617428975515972792,5517460152353732267,4283204509327410374,8138128718670267327,17496285863606685542,3336157426199468045,16592598816209811196,12594245722478175410,13821202489894796284,6981915081819735220,9286206256102969190,7256623644368659977,1264995134]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_14 : List (List Nat) := [[w21,w0,w4,w3,w2,w1,w10,w5],[w19,w21,w0,w4,w3,w2,w1,w5],[w0,w4,w42,w3,w2,w1,w5],[w0,w4,w3,w93,w2,w1,w5],[w65,w0,w4,w3,w2,w1,w5],[w0,w25,w4,w78,w3,w2,w1,w5],[w56,w0,w4,w45,w3,w2,w1,w5],[w479,w0,w4,w3,w2,w1,w5],[w136,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_14 : LevelN true s19_T 9 s19_d_9_14 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 889 [14043937119556990486,13153718607007147366,12925531090671000421,7365133730656772529,13143339836530977462,13123008958249096412,7956936840231739491,16588523292208444939,7667297716772398261,16594531407563279166,12733283659342394883,13140155388000515253,12703252343805751476,12733440537580495796,13022075559791081396,2250475315755640004,1621645443094756197,5431705412703477579,13138719069384895518,7257141005326333112,5411062541095450283,7381669997746439350,3335870683503965967,7332394879822259804,2189000890896396502,10871888195938805323,8808853595351359019,13261723263667567167,11725044518209237424,17607012440459672107,6592176895747133757,6609027023115061431,3139765591422359851,18018621023996107461,5206697445554012320,17461173018106480708,5109247890441499383,1980189084529434181,1964049188039363451,13493987024436769860,6396673171255938996,12109601237433814098,5815701096556787077,8870819523872904276,5887793569474509595,13113179974156203291,17677164817501337083,13312004674590954269,6139903722684988601,8880170045915478197,13511044272261096894,16081106197909388472,4197126490148748416,5425601544417172286,12912580561189182363,12957205717532587952,4195018920848198448,13092730144369638202,14028924919252956594,16375944988832535216,3833041687316148917,4481146172579459763,13599943663054873387,3139258193951896756,8888754550351126286,12923977933700379483,16114639758482191157,3121759491335008884,1020966043979033371,3544418914193320875,12917180481734631742,10030285904468128816,14054664855736759731,7017137763991629872,136382383381681601,1982067293259201336,13308800409898022958,845198688886897594,8232047075394810340,4620160243431549810,4463932675679234880,9952580647205645058,12734524159699888698,12361155822068869345,4880683718596602811,2158264229351275060,5351580286800837507,16263037789102268852,2209963512727019171]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_15 : List (List Nat) := [[w0,w4,w3,w2,w77,w1,w480,w5],[w24,w0,w4,w3,w2,w1,w99,w5],[w0,w4,w3,w481,w2,w1,w5],[w0,w482,w4,w3,w2,w1,w5],[w0,w4,w98,w3,w2,w1,w5],[w0,w4,w3,w263,w2,w1,w5],[w56,w483,w0,w4,w3,w2,w1,w5],[w24,w0,w91,w4,w3,w2,w1,w5],[w0,w91,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_15 : LevelN true s19_T 9 s19_d_9_15 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 802 [12889634408094373347,16369245658855385890,4014645994937659577,3653319470927280954,12804495887360535342,3869589551187700562,12964770355518944091,12905968211672020401,2167044012215884593,3326940953786948395,3760702642678907359,3137648974093290292,3720997535261338459,16083114424254290779,12876005399058364869,2158037014910426685,13705218805302936028,16403089757786465067,15788271406255644177,12904432909031773633,17531462298826419005,9591855721707829053,16195478300723639269,6071333076793046065,8886130663165805892,2187433433848329637,1958603059984277004,13478423817983146764,4470753208885329499,882243119803970233,13333763769232132894,1276578610155332279,13478291707965167387,6776715728734976780,6569505805220650587,6565698631270009886,17619282980049708062,17488354703740448029,1034453576809444893,16551261670890290811,12733840745261293763,16551926772300859319,12740596276925280453,16551264856812152763,13524084357977989313,4492432789162447335,5815588007952784987,16195478287219493716,16695319802804234161,12804267767850198451,12740596259744756453,16551257237540810959,2584840455969266481,16335032706707708727,11780065510917286800,1957688335907926947,12334140081826903339,4831009121206745387,6573200654187148099,219604096775828915,3156516149917521379,9492079170652345827,12273129407805307562,12295876650375752890,4268941761787439776,3112747165901820857,13077223763700333099,13347327321480436567,13378949544227877820,16887983061909257114,12291365416757226067,13210590334258541242,12877769387132826963,13410497654852682864,4286116483072481393,8912777000208676747,13054715049669538043,6769684029285028540,12225489189653720044,23562308105382304,15163]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_16 : List (List Nat) := [[w24,w484,w0,w4,w3,w2,w1,w5],[w0,w4,w123,w3,w2,w1,w5],[w213,w0,w4,w3,w2,w1,w5],[w24,w0,w4,w3,w2,w1,w485,w5],[w24,w0,w4,w3,w486,w2,w1,w5],[w0,w103,w4,w3,w2,w1,w5],[w24,w214,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w7,w2,w20,w1,w5],[w0,w4,w3,w2,w20,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_16 : LevelN true s19_T 9 s19_d_9_16 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 867 [4298838287493053354,12273129407805306090,12014033336750746138,12876683248544688699,8887777017479199650,13668675247226442165,4299545917651808483,4491190668713737131,16887983061909265979,9431696759955253843,5965954121842590788,4747440717435182578,12978037922637040206,8881577969411427137,13023077813641234612,4195730025170139983,16126073448870664762,2160191631829118336,838976440829127293,13473551527904432874,10024539886543682479,2200886180069653278,12258388473100770859,13450611248952159418,12446360967642951330,14672949741724679354,1418980359007772203,15122827736419220283,3810803832328414136,5667004571129679403,16509811106297002619,11665760473287710644,12951434097799711658,12298409925156713402,12892164895176043211,14649836522318767548,4268038752506264234,12818875988112563147,3107098792377433523,11953311958920508174,11907132287124355707,12284502246872823166,13599379639259413690,17691770166461562460,17531181064817843485,13021235496829349704,5022669556522727864,5167218277634651483,13045610583897978180,4990907284100348763,4950664648845902932,11183761185134129637,5443527635489043173,4196549869314458787,3165007927311614778,3112184443982000654,13092726845926978019,12876005399058364594,16373737176482919225,3581297917412652977,12338371161484383003,11230741189481086387,16400840446434859995,1867226806345413307,2167331735100122462,9677659176139878607,17501353275268863317,11204249553153497165,17501546789324789077,11204249553153539357,6147788805825368805,13065423397796010832,13308621465240542712,2159952185972340917,16767212276814623197,3337577817924110081,17325471511130639243,8390399963796871965,10471397496244092939,13337615457241758613,6347178842805803272,9333459036648344401,13239382156669623179,10068781853227147023,2225]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9_17 : List (List Nat) := [[w43,w0,w4,w3,w7,w2,w1,w5],[w0,w4,w3,w7,w2,w49,w1,w5],[w0,w4,w3,w2,w49,w1,w5],[w32,w0,w4,w3,w7,w2,w1,w5],[w0,w4,w3,w7,w10,w5],[w174,w0,w4,w3,w2,w1,w5],[w169,w0,w4,w3,w2,w1,w5],[w0,w175,w4,w3,w2,w1,w5],[w0,w4,w487,w3,w2,w1,w5],[w0,w4,w3,w2,w50,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9_17 : LevelN true s19_T 9 s19_d_9_17 := levelStep_fast (nl := 339) (nx := s19_x_8) (decHints s19_P 770 [5481197207737668949,5863617520099782929,13050114184599208159,13309747364390615221,6188397901936005393,17429280801741166680,7268611829337638941,11177524424948733273,4490462341755509788,12890880053459230347,17921319725043504472,6160381031471189533,16221556144012076309,6075688356594758849,11204249553690390100,17501546789318497621,11204249553153498653,6135404124277773029,6132589553931105557,10023758632876892043,12329080186763709275,4372764623811713713,2158495551229924638,4984994278798363454,4934613903501200222,12978873518530381748,6392038453000018757,4734509463205790034,10027470956325221563,1272352592505427681,1968553915998887873,13094415721439999413,16256616630305493432,16221556007603557719,5859382175480564833,1525406709038615422,3339901163744572389,16108061973611369867,12897763006697330145,4467363984541647839,14780239663632433095,16077475865554903519,5617327800556844673,1969728760712132006,9574521201219250974,16275757396874107739,4614910755872616886,13238796925994577991,13271645781786237825,845198688886897594,12962964884485019399,12817729457173234666,12818847497290691045,16116309274516369898,13423623053266036705,13455553602105434544,2279352182346070719,2209893418851311275,16911550627911480042,16263600737738809777,8455393500325012917,5119187466307614033,6320707138835494720,6564941511653857397,12740596259745192731,97120626032750799,16552295786319308213,16551257228950233281,4098802637360082497,12817457731827512606,882242762579001573,12994146383774069790,1971199010379406145,18090109835336768347,2165138898445253388,18167272798530838107,6043672499064135528,2006984703186845171,16107981740233898782,5617609277412604289,868221792280255414,868221792280255371,131992525707]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
def s19_d_9 : List (List Nat) := ((((s19_d_9_0 ++ s19_d_9_1) ++ (s19_d_9_2 ++ s19_d_9_3)) ++ ((s19_d_9_4 ++ s19_d_9_5) ++ (s19_d_9_6 ++ (s19_d_9_7 ++ s19_d_9_8)))) ++ (((s19_d_9_9 ++ s19_d_9_10) ++ (s19_d_9_11 ++ s19_d_9_12)) ++ ((s19_d_9_13 ++ s19_d_9_14) ++ (s19_d_9_15 ++ (s19_d_9_16 ++ s19_d_9_17)))))
theorem s19_l_9 : LevelN true s19_T 9 s19_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_9_0 s19_l_9_1) (LevelN_append s19_l_9_2 s19_l_9_3)) (LevelN_append (LevelN_append s19_l_9_4 s19_l_9_5) (LevelN_append s19_l_9_6 (LevelN_append s19_l_9_7 s19_l_9_8)))) (LevelN_append (LevelN_append (LevelN_append s19_l_9_9 s19_l_9_10) (LevelN_append s19_l_9_11 s19_l_9_12)) (LevelN_append (LevelN_append s19_l_9_13 s19_l_9_14) (LevelN_append s19_l_9_15 (LevelN_append s19_l_9_16 s19_l_9_17)))))
def s19_x_9 := toC16 s19_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_9 : 147 = s19_d_9.length := by decide +kernel
def s19_d_10_0 : List (List Nat) := [[w54,w0,w4,w3,w2,w1,w5],[w0,w4,w12,w3,w2,w1,w5],[w75,w0,w4,w3,w2,w1,w5],[w18,w0,w4,w3,w2,w1,w5],[w58,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w2,w28,w1,w5],[w39,w0,w4,w3,w2,w1,w5],[w13,w0,w4,w3,w2,w1,w5],[w0,w8,w4,w3,w2,w1,w5],[w0,w4,w3,w6,w2,w1,w5],[w21,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_10_0 : LevelN true s19_T 10 s19_d_10_0 := levelStep_fast (nl := 147) (nx := s19_x_9) (decHints s19_P 865 [13906185321260823272,9347371570008928744,17908664560323256200,10068073561681569069,12853236000414924984,2157984324073631218,4603519392027454236,9803078953006734844,17870837719827492363,7748083584097450226,3670636839120713864,12732814419009683636,4661004746838196406,12906737863633362811,12986682236209067035,13028674225821176821,5977327081493608123,16365504709000409587,2288380768696055475,5545820878837915121,2446554439846638799,13297150638698838152,9825597124666951809,13329405544861412856,13239078471520190091,3137868433978024946,12086108510176590271,8003730756695734907,12733337200513503729,14780234400059116784,1948681010903977483,12733278000763756299,863299194099462325,830926275416361979,9952829280280871608,13166391765057374367,17489834491455336624,4476000483729434413,12462224014650171179,652445054013012575,7712711163722558315,9839062532970569579,9779716666085115915,10069917399731709944,13401508043594398494,8039759106631907304,17334163314473573872,13050986659200245572,16135867491168506289,5887645536342638561,17878845336212695835,2159594897308907521,13438475324507261181,13288872707292553089,13110506220598270198,11488434103451169505,7758532474963973373,10317214012220877675,11465593944078298610,9838877231877153247,16264100112899206683,18094086693206555569,16765612147993156603,17428799169380230899,8036816164606412941,13515224397228914819,6265755158461812712,10337158001595381391,16077405497884421623,9868515841084879362,2191879020347072091,8069589292757491291,17849185372597247831,3314103242176028717,6571862635145886592,7762896728320570805,10317618904456457211,9286949680780904991,4579984356810011064,12030592086185634692,5735603622227481311,7740465066597656826,16073679075807025791,7757442108338598418,12806743881787539307,9275866481867354550,2196417462398586635,16123727113224779343,16438113301458974545,12732152100754219185,6560437398079336625,13812750823550144267,16000083276101368752,2160689212086525563,5242716910258495352,16103643218154430219,8356507308277428705,17672085322358519871,10444321798869714205,12731882234056477470,12973534293597926119,13437518291315985216,10308170531122871207,10322740186401427023,8024091281778548220,17356750911684167101,13335036449592507324,18406118211859468223,12613316700168730909,16192990625623236795,829275793186140592,13525117870812125966,12734966708670804192,8033201805838725872,17991782647862391280,16190974057854177225,12086108510310414259,18397146179996990075,103706155671303]) s19_cfg s19_l_9 s19_n_9 rfl (by decide +kernel)
def s19_d_10_1 : List (List Nat) := [[w0,w25,w4,w3,w2,w1,w5],[w0,w4,w3,w2,w77,w1,w5],[w56,w0,w4,w3,w2,w1,w5],[w24,w0,w4,w3,w2,w1,w5],[w0,w4,w3,w7,w2,w1,w5],[w0,w4,w3,w2,w1,w10,w5],[w19,w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_10_1 : LevelN true s19_T 10 s19_d_10_1 := levelStep_fast (nl := 147) (nx := s19_x_9) (decHints s19_P 566 [17573248107057035275,1968884335732526109,16097826251843958043,10439251212884639345,851793792111534514,16191444372964473614,800565345628763568,2165029706012556046,12805279701444266779,3099371489070276433,13050115307185803487,12333404386401303217,16082552459306786731,1016550046799491281,5721809581338653112,1963767397385730039,4661704524107225867,12889788876720223243,17522085306700063159,11664215399228709405,12807024448820535730,9633739126834442687,818348366465576795,13236331879837142619,9452481336526876901,845370490200211035,18311380941059866398,873236158919860040,818260051027168030,6569438982441131806,6565698631270009886,4602954302480157214,3155046661469813391,13791704373993020171,5561376069541143989,5264144717011663802,8875342650570386363,6411489047435639722,13453537278308513935,12805277087640915450,3152834142405602129,16264670565424409515,13454427452049831856,1993717681753273767,9171877486642106591,17563947260736135932,16106365532867865885,17694381114214186257,10041720448081835299,16644301442298593183,16080085657181879471,13106369871060136225,13807908207035371953,16097041510062226106,13071123404360120130,13807908207035371953,13046394919025507002,1998465736414051003,12805340896469932827,13453853807946611377,18041328976565101301,13106001680297746251,13262568196502041057,12319103231673376241,2187375148052381519,16914186351838694171,16264663956892803505,6564870700359884274,16551209915523473887,12808151302143717809,6593522399878809009,17358474612584177422,11482872258991215661,13096397012200382911,18176452358542046655,17636623803214847761,12805262190577667357,5696116379847908177,12805337025876063996,13045990971716557649,913011418009915825,12329636812692347739,1989403]) s19_cfg s19_l_9 s19_n_9 rfl (by decide +kernel)
def s19_d_10 : List (List Nat) := (s19_d_10_0 ++ s19_d_10_1)
theorem s19_l_10 : LevelN true s19_T 10 s19_d_10 := (LevelN_append s19_l_10_0 s19_l_10_1)
def s19_x_10 := toC16 s19_d_10
theorem s19_n_10 : 18 = s19_d_10.length := rfl
def s19_d_11 : List (List Nat) := [[w0,w4,w3,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_11 : LevelN true s19_T 11 s19_d_11 := levelStep_fast (nl := 18) (nx := s19_x_10) (decHints s19_P 48 [18023326511146266671,2284435926244794257,2448972768418456305,7273348518087958267,17379185340985835311,17955604304193859350,10319702156633206534,3401889728478022384,1593563124]) s19_cfg s19_l_10 s19_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 12 := lowSearch s19_B s19_l_11 (by decide +kernel)

def T_raw : Nat := 18368186892423849984
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_direct (T := T_raw) (Tp := s19_T) (V := 12) (by decide +kernel) s19_B (by change LowN true s19_R s19_T 12; exact s19_L) h hlt

end PEqualNP.Outside.L_meta_133457

theorem PEqualNP.Outside.L_meta_133457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368186892423849984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368186892423849984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.L_meta_133457.upper, PEqualNP.Outside.L_meta_133457.lower⟩
