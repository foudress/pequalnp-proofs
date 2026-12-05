import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25184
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
def w1 : Nat := 18446744069414584320
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18374966859414961920
def w4 : Nat := 18446462603027742720
def w5 : Nat := 12297829382473034410
def w6 : Nat := 4278255360
def w7 : Nat := 14757170082422194176
def w8 : Nat := 11574427654092267680
def w9 : Nat := 12297641735351828480
def w10 : Nat := 4042322160
def w11 : Nat := 13889313184910721216
def w12 : Nat := 17361376567555522560
def w13 : Nat := 3435973836
def w14 : Nat := 4294901760
def w15 : Nat := 5787390436101386480
def w16 : Nat := 14757170083281174528
def w17 : Nat := 6872211557990727680
def w18 : Nat := 14757395255531667456
def w19 : Nat := 3472328296227680304
def w20 : Nat := 14757395255531719884
def w21 : Nat := 18446462598732840960
def w22 : Nat := 18446744072850558156
def w23 : Nat := 3689292520605548544
def w24 : Nat := 723401728380766730
def w25 : Nat := 14757395259826621644
def w26 : Nat := 3674993375305596672
def w27 : Nat := 3689348813882916864
def w28 : Nat := 17361641477096079360
def w29 : Nat := 9838263505978427528
def w30 : Nat := 47851476196393130
def w31 : Nat := 13889313185719185648
def w32 : Nat := 280379743338240
def w33 : Nat := 1080880407521591040
def w34 : Nat := 17361641477904543792
def w35 : Nat := 18446744073692839680
def w36 : Nat := 18446744072648442048
def w37 : Nat := 11574251045037015040
def w38 : Nat := 3233857728
def w39 : Nat := 18229723555195321596
def w40 : Nat := 1080880403494997760
def w41 : Nat := 4042260480
def w42 : Nat := 768438411859724970
def w43 : Nat := 6148820867675914240
def w44 : Nat := 5787213827046133840
def w45 : Nat := 3422604288
def w46 : Nat := 868294004923223244
def w47 : Nat := 14699973488387620608
def w48 : Nat := 13889101254044418048
def w49 : Nat := 9982943851654580874
def w50 : Nat := 12249977906276641280
def w51 : Nat := 3472328299461538032
def w52 : Nat := 3689573990428311552
def w53 : Nat := 17361641477096141040
def w54 : Nat := 18374686483949813760
def w55 : Nat := 12288259087233755784
def w56 : Nat := 1083695196212432650
def w57 : Nat := 18446744072850505728
def w58 : Nat := 18446744073456844800
def w59 : Nat := 3435921408
def w60 : Nat := 868082077290777804
def w61 : Nat := 3689292524041469952
def w62 : Nat := 4026593280
def w63 : Nat := 14757395255733832908
def w64 : Nat := 17216961135462248174
def w65 : Nat := 14757170083277832192
def w66 : Nat := 18446462599591821312
def w67 : Nat := 4278190080
def w68 : Nat := 264917625139440
def w69 : Nat := 14757170078986272768
def w70 : Nat := 14757395255733783564
def w71 : Nat := 18422818335611355050
def w72 : Nat := 18377781652132396810
def w73 : Nat := 4557430887737720832
def w74 : Nat := 17361641480329937088
def w75 : Nat := 3472540227093983472
def w76 : Nat := 14757395255545037004
def w77 : Nat := 14757395259776093388
def w78 : Nat := 13889101254852931824
def w79 : Nat := 18446462602168762368
def w80 : Nat := 18446744070223048752
def w81 : Nat := 4557361348983324672
def w82 : Nat := 67555025218437360
def w83 : Nat := 6124988953138320640
def w84 : Nat := 18442521884633399280
def w85 : Nat := 2459565876494606882
def w86 : Nat := 855651072
def w87 : Nat := 1085086039514480640
def w88 : Nat := 18446462598985482240
def w89 : Nat := 225179981368524
def w90 : Nat := 3674993371882992384
def w91 : Nat := 12610271374108307200
def w92 : Nat := 17294086455919964160
def w93 : Nat := 12948890937695707296
def w94 : Nat := 3689348817318890700
def w95 : Nat := 13889313185716039872
def w96 : Nat := 14757395255545089228
def w97 : Nat := 14757395259823292364
def w98 : Nat := 1085367505901322240
def w99 : Nat := 18432388630850633676
def w100 : Nat := 15914838024376868060
def w101 : Nat := 18216212550151634124
def w102 : Nat := 18085043209519168250
def w103 : Nat := 18082228416801733360
def w104 : Nat := 14757395259823279308
def w105 : Nat := 13889313181676863488
def w106 : Nat := 17361641477111808240
def w107 : Nat := 14974187289516638208
def w108 : Nat := 9838113388854116352
def w109 : Nat := 5787125522518507520
def w110 : Nat := 18229670572478745804
def w111 : Nat := 18446462598749552640
def w112 : Nat := 38281180957114504
def w113 : Nat := 17506321826814554866
def w114 : Nat := 14699973487531969536
def w115 : Nat := 280375465148160
def w116 : Nat := 18446744070273564672
def w117 : Nat := 3675217675677662976
def w118 : Nat := 14699749188015554304
def w119 : Nat := 14757170083230646272
def w120 : Nat := 3472328299461488688
def w121 : Nat := 14757395259776105724
def w122 : Nat := 17361376563513262080
def w123 : Nat := 4919131752989213764
def w124 : Nat := 9259542123273814144
def w125 : Nat := 18374403900871474942
def w126 : Nat := 17651002172490708212
def w127 : Nat := 18378344610675883788
def w128 : Nat := 13474975696904305408
def w129 : Nat := 17510262536618963712
def w130 : Nat := 18226345803934399728
def w131 : Nat := 4340410370284600380
def w132 : Nat := 14916149568230969088
def w133 : Nat := 14738254668489084040
def w134 : Nat := 1148435428713435120
def w135 : Nat := 18446744072837188608
def w136 : Nat := 4539697697900265216
def w137 : Nat := 13835269165792952064
def w138 : Nat := 9259542123812790432
def w139 : Nat := 1081144290312257280
def w140 : Nat := 17293822573380960000
def w141 : Nat := 18446744073692774400
def w142 : Nat := 14757451549668016128
def w143 : Nat := 808464432
def w144 : Nat := 13889366167627297008
def w145 : Nat := 13889101254852870144
def w146 : Nat := 3472275313511104512
def w147 : Nat := 18389322083230547712
def w148 : Nat := 17339123139398922400
def w149 : Nat := 11574515958619894000
def w150 : Nat := 71776119077928960
def w151 : Nat := 14700029562624999168
def w152 : Nat := 18386788988828188458
def w153 : Nat := 12286007253059807872
def w154 : Nat := 18370463191067066096
def w155 : Nat := 3684563667122271010
def w156 : Nat := 1084258154755919628
def w157 : Nat := 759431075163933322
def w158 : Nat := 3038287259199220266
def w159 : Nat := 1012762419733073422
def w160 : Nat := 17149969068787297792
def w161 : Nat := 216176080698999552
def w162 : Nat := 12587190073825341102
def w163 : Nat := 17197820544983690922
def w164 : Nat := 14902075604643794638
def w165 : Nat := 18394107449893519172
def w166 : Nat := 17654379923751630080
def w167 : Nat := 17207390840222969548
def w168 : Nat := 12252792698994076170
def w169 : Nat := 4539697694678990592
def w170 : Nat := 144680345676153346
def w171 : Nat := 17221992577981533952
def w172 : Nat := 8319261163033522416
def w173 : Nat := 8102240644569821424
def w174 : Nat := 9259626012575059148
def w175 : Nat := 18446744071014645760
def w176 : Nat := 11574532513023918080
def w177 : Nat := 5497769246712594432
def w178 : Nat := 3472540230327791856
def w179 : Nat := 3472275316744974576
def w180 : Nat := 3674937300212580096
def w181 : Nat := 3458817294405267456
def w182 : Nat := 13835269165541289984
def w183 : Nat := 3472328299448954928
def w184 : Nat := 18446744073441177600
def w185 : Nat := 264917609410800
def w186 : Nat := 263886817259520
def w187 : Nat := 4629912348881109184
def w188 : Nat := 15914873346187918588
def w189 : Nat := 1157478087220277296
def w190 : Nat := 10127482910086532108
def w191 : Nat := 18446744070762066160
def w192 : Nat := 12659353634660679680
def w193 : Nat := 4629912349150605552
def w194 : Nat := 18446462601966649344
def w195 : Nat := 3458817294656929536
def w196 : Nat := 13527462202737033216
def w197 : Nat := 18446462602172104704
def w198 : Nat := 18446744072648392704
def w199 : Nat := 4557361352217133056
def w200 : Nat := 18446462599793934336
def w201 : Nat := 4919056694427058176
def w202 : Nat := 18446462599541293056
def w203 : Nat := 18446515582257868848
def w204 : Nat := 17361641477904593136
def w205 : Nat := 14757170083230707952
def w206 : Nat := 13889366164393488624
def w207 : Nat := 1085086036280672256
def w208 : Nat := 17361429547038289968
def w209 : Nat := 14974415773995368448
def w210 : Nat := 13889313181676912832
def w211 : Nat := 4557361348174872576
def w212 : Nat := 3472540226285531376
def w213 : Nat := 18229723554386857164
def w214 : Nat := 18446687778714209484
def w215 : Nat := 858980352
def w216 : Nat := 18378908608601456640
def w217 : Nat := 67818908009165040
def w218 : Nat := 18422537230001766400
def w219 : Nat := 10272304543006887566
def w220 : Nat := 18212834798890712256
def w221 : Nat := 1224997790627664128
def w222 : Nat := 17795682518166861558
def w223 : Nat := 11024980115648977152
def w224 : Nat := 9404222468949967490
def w225 : Nat := 18391855615719571260
def w226 : Nat := 17366145149486297344
def w227 : Nat := 15911460273115946192
def w228 : Nat := 12613086166825742090
def w229 : Nat := 12613649125369229068
def w230 : Nat := 3688504376926679856
def w231 : Nat := 363108260549100810
def w232 : Nat := 765623619142290080
def w233 : Nat := 940140767623253260
def w234 : Nat := 18377218693588909832
def w235 : Nat := 13763210471169638144
def w236 : Nat := 10304393179985645312
def w237 : Nat := 17938111029669066992
def w238 : Nat := 3074316605982386858
def w239 : Nat := 18429010879589711808
def w240 : Nat := 1083132237668945672
def w241 : Nat := 3327647950551526958
def w242 : Nat := 12655308057587265440
def w243 : Nat := 18017488184300730890
def w244 : Nat := 360293467831665920
def w245 : Nat := 18378907569219370766
def w246 : Nat := 12322036599842974464
def w247 : Nat := 18375529817958448898
def w248 : Nat := 17222027762353630976
def w249 : Nat := 191968863329059498
def w250 : Nat := 12297266423929547432
def w251 : Nat := 1084821113299406606
def w252 : Nat := 18384537154654240546
def w253 : Nat := 13455272147882261178
def w254 : Nat := 18388477864458649392
def w255 : Nat := 12731870419501494448
def w256 : Nat := 10127624197330734220
def w257 : Nat := 11719107999768421026
def w258 : Nat := 17505758868271067888
def w259 : Nat := 9991951188350372522
def w260 : Nat := 18397485201154441040
def w261 : Nat := 17362204439681888498
def w262 : Nat := 12288822045777242762
def w263 : Nat := 15924971278159633664
def w264 : Nat := 18062524867779689130
def w265 : Nat := 922126094231669964
def w266 : Nat := 1128731879691390890
def w267 : Nat := 12295014589755599520
def w268 : Nat := 6144129543616877892
def w269 : Nat := 17348130476094714048
def w270 : Nat := 18082791375345220338
def w271 : Nat := 6172840429334713770
def w272 : Nat := 15982393049595305420
def w273 : Nat := 9982380893111093896
def w274 : Nat := 795460421947099914
def w275 : Nat := 16927600444109941482
def w276 : Nat := 578721382704613384
def w277 : Nat := 9799982325021313024
def w278 : Nat := 18413248040372076424
def w279 : Nat := 12153149036796881064
def w280 : Nat := 18441958926089912302
def w281 : Nat := 66992066674950382
def w282 : Nat := 14178673876263027908
def w283 : Nat := 720586935663331840
def w284 : Nat := 2814792717434890
def w285 : Nat := 12316969972951591662
def w286 : Nat := 12658122850304700330
def w287 : Nat := 9847833801217706154
def w288 : Nat := 18229446478265057532
def w289 : Nat := 2314885530818453536
def w290 : Nat := 2497847057451721386
def w291 : Nat := 2459715994191571626
def w292 : Nat := 8102028714242486320
def w293 : Nat := 18446744073456906480
def w294 : Nat := 17361429550272098352
def w295 : Nat := 15914595186925895680
def w296 : Nat := 18446744072635858944
def w297 : Nat := 12659337080509235200
def w298 : Nat := 12442545049960238284
def w299 : Nat := 11529495425811808000
def w300 : Nat := 14757395259287653580
def w301 : Nat := 14757395257687592140
def w302 : Nat := 17072301761572424908
def w303 : Nat := 5497769248548506828
def w304 : Nat := 6845471437881409280
def w305 : Nat := 9187118060595511296
def w306 : Nat := 12948974826996932768
def w307 : Nat := 12948693356315148288
def w308 : Nat := 225176545447116
def w309 : Nat := 5497853136012599116
def w310 : Nat := 12610095453590060800
def w311 : Nat := 14757395256609652928
def w312 : Nat := 3689348814152413232
def w313 : Nat := 5764871410103156480
def w314 : Nat := 13816831724474728448
def w315 : Nat := 12731729131987795968
def w316 : Nat := 4919281870971404236
def w317 : Nat := 4557430890971578560
def w318 : Nat := 3689348817116774592
def w319 : Nat := 13835269164735971328
def w320 : Nat := 3689573993864232960
def w321 : Nat := 9259400836568621216
def w322 : Nat := 4629700418284310608
def w323 : Nat := 13889101254849785856
def w324 : Nat := 14757395256387318528
def w325 : Nat := 3689348817305521152
def w326 : Nat := 18374966855992357632
def w327 : Nat := 9187061766459162624
def w328 : Nat := 4340569318434327756
def w329 : Nat := 1085367509943582720
def w330 : Nat := 14757395255746415820
def w331 : Nat := 14973342865391616000
def w332 : Nat := 14757395256542247996
def w333 : Nat := 14757395256400688076
def w334 : Nat := 9259542123810693248
def w335 : Nat := 9838113388851888128
def w336 : Nat := 13889365962274173120
def w337 : Nat := 14757395256390700236
def w338 : Nat := 5497769246392582144
def w339 : Nat := 16131837570565786828
def w340 : Nat := 1374442311598145536
def w341 : Nat := 6872211556390666240
def w342 : Nat := 1600061440
def w343 : Nat := 5787390434753904640
def w344 : Nat := 1347481840
def w345 : Nat := 3233808384
def w346 : Nat := 18446744070475677696
def w347 : Nat := 1061093376
def w348 : Nat := 13889101255105511424
def w349 : Nat := 3221274624
def w350 : Nat := 13889313185967701952
def w351 : Nat := 1056980736
def w352 : Nat := 13889313181689446592
def w353 : Nat := 18446674532832952512
def w354 : Nat := 211934100111552
def w355 : Nat := 13889313185971814592
def w356 : Nat := 18446744072901033984
def w357 : Nat := 3486449664
def w358 : Nat := 3472275316997554176
def w359 : Nat := 18229723551759347760
def w360 : Nat := 3472328299700617008
def w361 : Nat := 3472936704
def w362 : Nat := 3472328299714129968
def w363 : Nat := 18446744070223098096
def w364 : Nat := 808513776
def w365 : Nat := 17361641480329887744
def w366 : Nat := 18229710308707663872
def w367 : Nat := 868068831611584512
def w368 : Nat := 14757170079188385792
def w369 : Nat := 3422552064
def w370 : Nat := 14757170083277897472
def w371 : Nat := 855703296
def w372 : Nat := 14757170078999642112
def w373 : Nat := 18446744072648454384
def w374 : Nat := 3233870064
def w375 : Nat := 17361641477904531456
def w376 : Nat := 3689292524041522380
def w377 : Nat := 17578658684998975488
def w378 : Nat := 3689292523839418608
def w379 : Nat := 3689292524028165888
def w380 : Nat := 3422617344
def w381 : Nat := 3472275316744912896
def w382 : Nat := 14974187286282829824
def w383 : Nat := 13902824186733134064
def w384 : Nat := 3674937300212514816
def w385 : Nat := 14771525302815227904
def w386 : Nat := 18229670572276580352
def w387 : Nat := 17361376566747070464
def w388 : Nat := 1085367506103487692
def w389 : Nat := 264914391331056
def w390 : Nat := 17361376564321714176
def w391 : Nat := 1085086038706028544
def w392 : Nat := 264916816687344
def w393 : Nat := 17361376567757688012
def w394 : Nat := 202165452
def w395 : Nat := 3526372315597111536
def w396 : Nat := 14699749188015489024
def w397 : Nat := 3746713415012253696
def w398 : Nat := 17578450068735787008
def w399 : Nat := 11718966712524218914
def w400 : Nat := 18446744069616749772
def w401 : Nat := 868294008157031628
def w402 : Nat := 12297829382304563200
def w403 : Nat := 14757395258765475840
def w404 : Nat := 13889101254246583500
def w405 : Nat := 4026531840
def w406 : Nat := 17361376567807246080
def w407 : Nat := 251723520
def w408 : Nat := 17361376563528990720
def w409 : Nat := 17578393771416158208
def w410 : Nat := 864704326017272832
def w411 : Nat := 14973571340471959500
def w412 : Nat := 216176081504318208
def w413 : Nat := 13892690932950368460
def w414 : Nat := 1080863914847109120
def w415 : Nat := 17365598688180633600
def w416 : Nat := 13889326427356056780
def w417 : Nat := 3689292523839356928
def w418 : Nat := 225179779255500
def w419 : Nat := 17361641477917126896
def w420 : Nat := 18446462599605190656
def w421 : Nat := 17361641480333082864
def w422 : Nat := 3689292524028100608
def w423 : Nat := 14757395255746366668
def w424 : Nat := 18446462599001210880
def w425 : Nat := 868082077278194700
def w426 : Nat := 1085086039498752000
def w427 : Nat := 17361641477111869680
def w428 : Nat := 225179967999180
def w429 : Nat := 14757183324867529740
def w430 : Nat := 224303794670592
def w431 : Nat := 14757451334916308940
def w432 : Nat := 56075948667648
def w433 : Nat := 14757170955172970700
def w434 : Nat := 17361377594321142000
def w435 : Nat := 9838263506551081096
def w436 : Nat := 868082077290728460

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 202102117111825102
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,64,128,512]
def s2_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12465028069888666876
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s3_QM : List Nat := [1,2,256,512,4096,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12172289627275438316
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s4_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9849522676848167088
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,32,128,2048,32768]
def s5_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,0,1,3]]
def s5_d_3 : List (List Nat) := [[w29,w2,w0,w3],[w82,w5,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 4 [12816]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 628261734531467448
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,32,128,2048]
def s6_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,0,1,3]]
def s6_d_3 : List (List Nat) := [[w29,w2,w0,w3],[w82,w5,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 4 [12816]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 9849653518731902896
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (5787213827046133840,3,[4,1,3],true) := mkSlice (w := 4) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (17361641481138401520,5,[4,3,1,0],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(17361376567555522560,3,[3,1,0],true),(6148914691236517205,4,[2,3,1,4],false),(12297829382473034410,4,[1,2,3,4],false),(1229782938247303441,3,[2,3,4],false),(14757395258967641292,4,[0,3,2,4],false),(5787213827046133840,3,[4,1,3],true),(18446462603027742720,5,[0,1,2,3],false),(17361641481138401520,5,[4,3,1,0],true),(12297641735351828480,3,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_8
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(0,0,1)]),(7,[(2,2,3)]),(8,[]),(7,[]),(6,[(2,2,3)]),(7,[(0,0,1)]),(6,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,7,8,10,11,13,14,21,27,31],[0,3,6,17,19,22,24,25,26,29])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,128,256,1024,2048,8192,16384,2097152,134217728,2147483648]
def s7_QM : List Nat := [1,8,64,131072,524288,4194304,16777216,33554432,67108864,536870912]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 13 13 1023 10 10 1024 (ofL [1127000493261825,1074791425]) (ofL [1152921504606846975,1099511627775]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[9,12,1,2,3,4,13,14,15,16,10,18,11,0,5,6],[7,8,17,19]]
def s7_d_4 : List (List Nat) := [[w82,w29,w2,w3,w4],[w29,w2,w0,w54,w3],[w82,w123,w2,w3,w4],[w123,w2,w0,w54,w3],[w82,w5,w2,w3,w216],[w82,w5,w2,w54,w3],[w217,w5,w2,w54,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [43]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 7 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w29,w2,w0,w3,w4],[w123,w2,w0,w3,w4],[w82,w5,w2,w3,w4],[w5,w2,w0,w54,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 7) (nx := s7_x_4) (decHints s7_P 40 [2471198817481138738,13402830793166050355,800386309412665447,17]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 4 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w5,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 4) (nx := s7_x_5) (decHints s7_P 31 [2167114474101875554,16177457756302033376,1972498]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 9849653793609809904
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,22,23),(1,20,22),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[4,6,8,9,20,23,27],[0,19,22,24,25,26,28])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,64,256,512,1048576,8388608,134217728]
def s8_QM : List Nat := [1,524288,4194304,16777216,33554432,67108864,268435456]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 127 7 7 128 4432676798593 562949953421311 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w5,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [1504]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 12609145457021333244
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s9_QM : List Nat := [1,2,256,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,3,1]]
def s9_d_3 : List (List Nat) := [[w83,w2,w0,w3],[w5,w0,w39,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [12816]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 786453085251308266
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512,2048]
def s10_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9845019008500271264
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [32,128,2048,32768]
def s11_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12172381848813239500
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,8,12),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(6148914691236517205,4,[1,2,3,4],false),(5787213827046133840,3,[1,3,4],false),(3689348814741910323,4,[2,0,3,4],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,3)]),(0,[(1,1,2)]),(4,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,10,11,12,13,14,18,19,21,22,27,29,31],[4,5,8,9,17,20,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,1024,2048,4096,8192,16384,262144,524288,2097152,4194304,134217728,536870912,2147483648]
def s12_QM : List Nat := [16,32,256,512,131072,1048576,33554432,67108864,268435456,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 7 7 1023 13 10 1024 (ofL [1127000493261825,1127000493261825,1]) (ofL [1152921504606846975,1152921504606846975,1023]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1,6,7,9,10,4,13,14,15,8,11,12,16,17],[3,5,18]]
def s12_d_3 : List (List Nat) := [[w43,w2,w0,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w5,w2,w148,w3,w4],[w5,w2,w0,w3,w218],[w19,w9,w2,w3,w4],[w9,w2,w0,w54,w3],[w149,w5,w2,w3,w4],[w43,w149,w2,w3,w4],[w19,w43,w2,w3,w4],[w23,w43,w2,w0,w3],[w150,w43,w2,w0,w3],[w5,w2,w0,w147,w4],[w5,w151,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 2 [68]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 11 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w5,w2,w64,w0,w3,w4],[w5,w2,w0,w3,w71,w4],[w83,w5,w2,w0,w3,w4],[w9,w2,w0,w3,w4],[w43,w5,w2,w0,w3,w4],[w43,w2,w0,w3,w4],[w19,w5,w2,w3,w4],[w5,w2,w0,w3,w99,w4],[w90,w5,w2,w0,w3,w4],[w23,w5,w2,w0,w3,w4],[w5,w2,w0,w54,w3,w4],[w150,w5,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 11) (nx := s12_x_4) (decHints s12_P 37 [12692926823069256452,730279304190146321,183157600467024]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 12 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w5,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 12) (nx := s12_x_5) (decHints s12_P 33 [1324428873410031937,12908340810925222683,528856342019]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 108088040349499776
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[0,1],[1,0],[1],[0],[0,1,0]],[7,8],[0,1,2,3,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [128,256]
def s13_QM : List Nat := [1,2,4,8,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 16383 2 14 16384 16385 268435455 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,6,4,8,2,22,54,21,37,11,45,47,129,27,31,376],[36,50,5,40,14,16,19,189,60,28,32,249,627,13,265,26],[39,320,634,7,64,1,3,9,10,188,52,29,65,169,138,18],[514,394,417,178,63,61,73,76,79,81,83,84,86,46,89,90],[96,99,101,338,228,109,41,42,74,110,82,87,158,191,195,56],[197,198,163,165,85,121,131,30,66,33,34,374,251,256,15,264],[267,518,277,531,162,537,414,419,398,48,175,301,426,303,295,429],[678,433,186,190,38,694,323,218,97,98,226,103,209,482,44,107],[359,266,244,242,250,342,25,23,17,49,51,141,142,148,80,58],[153,120,53,94,160,166,132,137,173,57,174,504,377,258,625,136],[386,20,271,272,273,261,650,528,529,530,408,525,164,500,415,168],[170,150,128,297,543,431,501,497,184,679,563,68,441,442,390,449],[202,328,375,702,157,579,402,314,59,519,687,682,699,657,435,452],[192,88,565,461,91,216,459,212,465,707,665,92,95,100,592,225],[721,475,714,105,477,221,719,230,231,604,224,718,481,606,130,111],[112,43,113,610,93,580,601,114,115,108,608,488,241,118,119,270],[738,493,106,618,495,369,171,344,12,345,346]]
def s13_d_2 : List (List Nat) := [[w124,w125,w3],[w5,w39,w152],[w219,w0,w3],[w153,w39,w3],[w5,w220,w3],[w112,w221,w0],[w29,w222,w3],[w29,w223,w0],[w224,w39,w3],[w5,w39,w225],[w29,w0,w226],[w29,w154,w3],[w49,w126,w3],[w5,w100,w127],[w5,w100,w72],[w55,w126,w3],[w5,w227,w3],[w49,w128,w0],[w49,w0,w129],[w49,w130,w3],[w5,w101,w127],[w5,w101,w72],[w5,w228,w2],[w5,w229,w2],[w55,w128,w0],[w55,w0,w129],[w55,w130,w3],[w42,w155,w0],[w42,w56,w2],[w42,w156,w2],[w42,w230,w0],[w157,w90,w0],[w30,w231,w2],[w232,w40,w2],[w30,w233,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 35 = s13_d_2.length := rfl
def s13_d_3_0 : List (List Nat) := [[w5,w2,w0,w3],[w29,w5,w126,w3],[w29,w64,w0,w3],[w29,w5,w128,w0],[w5,w2,w113,w3],[w49,w2,w0,w3],[w5,w2,w0,w72],[w5,w91,w2,w0],[w124,w5,w39,w3],[w5,w2,w0,w234],[w5,w235,w2,w0],[w5,w2,w0,w152],[w236,w5,w2,w0],[w158,w5,w39,w3],[w42,w2,w0,w3],[w5,w2,w237,w3],[w238,w2,w0,w3],[w5,w39,w3,w239],[w55,w2,w0,w3],[w153,w2,w0,w3],[w240,w5,w2,w3],[w112,w64,w0,w3],[w112,w90,w5,w0],[w131,w5,w2,w3],[w131,w5,w11,w3],[w131,w5,w39,w3],[w29,w0,w125,w3],[w159,w29,w0,w3],[w29,w160,w0,w3],[w161,w5,w11,w3],[w241,w5,w0,w3],[w24,w29,w39,w3],[w29,w162,w0,w3],[w29,w5,w0,w129],[w29,w163,w0,w3],[w29,w5,w130,w3],[w40,w8,w50,w2],[w5,w242,w2,w3],[w49,w0,w39,w3],[w5,w2,w102,w72],[w49,w64,w0,w3],[w5,w2,w102,w127],[w30,w2,w102,w84],[w55,w64,w0,w3],[w55,w0,w39,w3],[w5,w2,w103,w3],[w5,w2,w243,w3],[w30,w244,w2,w0],[w5,w2,w0,w245],[w5,w246,w2,w0],[w5,w2,w0,w247],[w5,w2,w248,w0],[w5,w2,w154,w3],[w249,w2,w0,w3],[w56,w5,w2,w3],[w250,w2,w0,w3],[w251,w5,w2,w3],[w5,w2,w113,w252],[w5,w91,w100,w0],[w24,w253,w2,w3],[w24,w5,w100,w3],[w49,w164,w0,w3],[w5,w100,w3,w84],[w30,w2,w113,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_0 : LevelN true s13_T 3 s13_d_3_0 := levelStep_fast (nl := 35) (nx := s13_x_2) (decHints s13_P 28 [17849942093169724096,11317506559467851696,17994226803554520971,43877]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3_1 : List (List Nat) := [[w49,w2,w0,w254],[w49,w2,w132,w0],[w24,w255,w2,w3],[w24,w256,w0,w3],[w49,w114,w0,w3],[w40,w257,w2,w3],[w5,w2,w258,w3],[w259,w2,w0,w3],[w50,w2,w0,w165],[w40,w5,w2,w72],[w24,w2,w0,w260],[w24,w2,w0,w165],[w56,w5,w2,w72],[w5,w2,w261,w3],[w262,w2,w0,w3],[w5,w91,w2,w84],[w30,w2,w263,w0],[w24,w5,w91,w2],[w42,w2,w0,w166],[w24,w5,w2,w132],[w24,w133,w0,w3],[w24,w2,w148,w3],[w30,w24,w40,w2],[w24,w2,w264,w3],[w24,w5,w101,w3],[w30,w2,w103,w3],[w30,w83,w2,w0],[w5,w167,w103,w3],[w42,w0,w101,w3],[w55,w167,w0,w3],[w5,w101,w3,w84],[w42,w265,w0,w3],[w42,w40,w2,w0],[w42,w2,w0,w71],[w42,w83,w2,w0],[w42,w2,w0,w99],[w42,w90,w2,w0],[w42,w2,w0,w84],[w134,w5,w2,w0],[w56,w50,w5,w2],[w134,w5,w2,w3],[w50,w133,w0,w3],[w266,w5,w2,w0],[w56,w5,w2,w92],[w56,w5,w114,w2],[w30,w56,w5,w2],[w40,w267,w2,w3],[w30,w268,w2,w0],[w30,w156,w5,w2],[w55,w2,w269,w3],[w56,w5,w133,w3],[w56,w155,w5,w3],[w5,w2,w270,w3],[w157,w2,w0,w3],[w40,w168,w5,w2],[w30,w271,w2,w0],[w40,w134,w5,w2],[w30,w2,w272,w0],[w273,w2,w0,w3],[w274,w5,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_1 : LevelN true s13_T 3 s13_d_3_1 := levelStep_fast (nl := 35) (nx := s13_x_2) (decHints s13_P 52 [18136592811343085327,13123467676057083697,17446788824832105905,8799917082947428225,5904454544060525343,3308920857532652575,13573798653116938015,17725921731012452863]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3 : List (List Nat) := (s13_d_3_0 ++ s13_d_3_1)
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := (LevelN_append s13_l_3_0 s13_l_3_1)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 124 = s13_d_3.length := by decide +kernel
def s13_d_4_0 : List (List Nat) := [[w24,w8,w2,w0,w3],[w24,w5,w2,w0,w3],[w124,w5,w2,w0,w3],[w5,w2,w275,w0,w3],[w276,w5,w2,w0,w3],[w158,w5,w2,w0,w3],[w277,w5,w2,w0,w3],[w5,w2,w0,w3,w278],[w112,w5,w2,w0,w3],[w169,w5,w2,w0,w3],[w29,w5,w64,w0,w3],[w29,w64,w0,w3],[w29,w5,w0,w39,w3],[w24,w29,w2,w0,w3],[w29,w50,w2,w0,w3],[w40,w8,w5,w2,w3],[w24,w5,w2,w102,w3],[w24,w5,w2,w39,w3],[w5,w2,w102,w3,w84],[w30,w2,w64,w0,w3],[w279,w5,w2,w0,w3],[w5,w2,w0,w125,w3],[w159,w5,w2,w0,w3],[w170,w5,w2,w0,w3],[w5,w2,w160,w0,w3],[w5,w2,w0,w3,w280],[w281,w5,w2,w0,w3],[w161,w5,w2,w0,w3],[w29,w5,w2,w0,w3],[w24,w5,w164,w0,w3],[w5,w162,w2,w0,w3],[w5,w2,w113,w3],[w24,w5,w282,w0,w3],[w49,w5,w2,w0,w3],[w49,w2,w0,w3],[w5,w2,w64,w0,w3],[w283,w5,w2,w0,w3],[w24,w5,w2,w0,w72],[w5,w2,w0,w3,w72],[w5,w2,w0,w72],[w284,w5,w2,w0,w3],[w24,w5,w2,w0,w166],[w5,w91,w2,w0,w3],[w5,w91,w2,w0],[w24,w19,w5,w2,w3],[w24,w44,w5,w2,w3],[w24,w2,w0,w3,w71],[w30,w24,w2,w0,w3],[w24,w5,w2,w92,w3],[w24,w40,w5,w2,w3],[w30,w50,w2,w0,w3],[w30,w5,w2,w0,w3],[w50,w5,w2,w103,w3],[w5,w2,w163,w0,w3],[w5,w2,w103,w3],[w42,w2,w92,w0,w3],[w42,w5,w2,w0,w3],[w42,w2,w0,w3],[w40,w5,w2,w92,w0],[w40,w5,w2,w0,w3],[w50,w5,w2,w0,w71],[w50,w2,w0,w3,w71],[w50,w5,w2,w0,w99],[w40,w50,w5,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 124) (nx := s13_x_3) (decHints s13_P 244 [2022596380756996288,8055843618839523887,15379559935833993650,5977918086398817011,8036382642648610415,16945722083112854265,14337126691513513775,17796026596551015791,13876417488069920760,18162801393247655925,14049875517375807287,16353897904722489164,16050599734195435647,2589921135604778962,1949006679155725343,9203099791139271743,13391242282510833660,15582326393385292532,1797094546522211322,14899102859476805876,11743768644500767173,6409905644577934143,10366578380018488049,10347293440671054070,18437050452723874042,17338838618004754408,4177573672173870873,2264220951968281759,11457456233476680176,11093227078790623480,9436690074230573727,17514432974238121119,15272204480057225209,17487302526701403711,17874570270250176368,5722666924101644160,11166868313307314928,14893363271552400047,24440208120]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w30,w5,w2,w0,w71],[w40,w5,w2,w3,w84],[w30,w5,w2,w0,w99],[w55,w5,w2,w0,w3],[w55,w2,w0,w3,w99],[w55,w2,w0,w3],[w56,w5,w2,w0,w3],[w56,w5,w2,w3,w71],[w56,w5,w2,w3],[w50,w5,w2,w0,w3],[w5,w285,w2,w0,w3],[w168,w5,w2,w0,w3],[w5,w2,w0,w3,w71],[w30,w83,w5,w2,w0],[w30,w83,w2,w0,w3],[w30,w83,w2,w0],[w30,w40,w5,w2,w0],[w5,w286,w2,w0,w3],[w287,w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 124) (nx := s13_x_3) (decHints s13_P 72 [13826315430068699376,6626131727083340018,8931288478389813117,18068218441061103807,17748498064765767611,356998015056986059,8981259437904493071,4565855012904562895,5709712274511783153,11670461938890924791,17345288299113937967,48687227914997520]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := (s13_d_4_0 ++ s13_d_4_1)
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append s13_l_4_0 s13_l_4_1)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 83 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := [[w29,w5,w2,w0,w3],[w5,w2,w64,w0,w3],[w24,w5,w2,w0,w3],[w50,w5,w2,w0,w3],[w5,w2,w0,w3,w71],[w30,w5,w2,w0,w3],[w40,w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 83) (nx := s13_x_4) (decHints s13_P 196 [14925725215816765196,908126085256023067,18289087273361002493,4366890596124577772,801069907000227343,18132019026060883727,8592856123062582029,1005652159138495669,16115601236752003100,1005552724114470929,14501456367956503383,12402343559925135541,14708187570667314988,5756430797933425167,17402435643173566142,16120650207209840419,7768955634917964928,15122943641381887835,135022199825171960,17320681086354464247,11345444838102262541,12527643030455580431,15201568898067619740,17406939265014661599,16099510078040760244,11389032677397033281,17442968839153967327,16101509919057869853,2158276916333049920,17366406906270310249,13608130820543549197,14317149931641642491,15131494693249224185,15398756773816517087,16070846760274056446,5041866770994085265,3889384184950546655,18123012490529559007,5710298184830404893,6229495]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 7 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 7) (nx := s13_x_5) (decHints s13_P 24 [12879314547005258432,18425275817643262663,30463621016545]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 3381691970726276846
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s14_QM : List Nat := [1,16,256,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 211109453807616750
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512]
def s15_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 202361601856040654
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,5,13),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (12297829382473034410,5,[4,3,2,1],true) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(11574427654092267680,3,[1,3,4],false),(12297829382473034410,5,[4,3,2,1],true),(17361641481138401520,4,[1,0,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(1080880403494997760,3,[0,1,4],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(12297641735351828480,3,[3,2,1],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(0,0,1)]),(7,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,7,9,10,11,13,14,19,22,25],[0,5,8,12,16,20,21,24,27,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,128,512,1024,2048,8192,16384,524288,4194304,33554432]
def s16_QM : List Nat := [1,32,256,4096,65536,1048576,2097152,16777216,134217728,536870912,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 10 10 2047 11 11 2048 (ofL [36046397799139329,1126449931223104]) (ofL [1152921504606846975,1152921504606846975,1]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,3,4,6,7,5,0,1,10,12,13,14,15,16,17,19],[8,9,11,18,20,21,22]]
def s16_d_3 : List (List Nat) := [[w5,w2,w288,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w289,w85,w2,w3,w4],[w170,w85,w2,w3,w4],[w85,w2,w39,w3,w4],[w85,w19,w2,w3,w4],[w85,w2,w0,w54,w3],[w115,w85,w2,w0,w3],[w5,w2,w39,w54,w3],[w115,w5,w2,w39,w3],[w290,w2,w0,w3,w4],[w115,w5,w114,w2,w0],[w90,w5,w2,w0,w54],[w291,w2,w0,w3,w4],[w5,w151,w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 3 [2166]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 13 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w85,w2,w0,w3,w4],[w5,w2,w39,w3,w4],[w19,w5,w2,w3,w4],[w5,w114,w2,w0,w3,w4],[w90,w5,w2,w0,w3,w4],[w5,w7,w2,w0,w3,w4],[w23,w5,w2,w0,w3,w4],[w5,w2,w0,w54,w3,w4],[w5,w2,w0,w54,w3],[w115,w5,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 13) (nx := s16_x_4) (decHints s16_P 65 [2407562887478884352,6171922096162807314,12907786065195178160,3831214962551511883,7717880258656220571,884292459]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 10 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w5,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 10) (nx := s16_x_5) (decHints s16_P 33 [4220461850529137120,2387225710419882163,226361914289]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 12465115996459171060
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,7,[2,3,4,0],true) := mkSlice (w := 2) s17_B s13_B s13_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,7,[2,3,4,0],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[2,4,7,11,12,19,20,29],[0,3,9,17,25,28])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,16,128,2048,4096,524288,1048576,536870912]
def s17_QM : List Nat := [1,8,512,131072,33554432,268435456]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 8 6 64 4467856773185 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_7 : List (List Nat) := [[w5,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [102368]) s17_cfg (LevelN_nil true s17_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 9845056434845297322
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,17,21),(3,19,27),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,13,21,23,27,31],[0,17,19,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,8192,2097152,8388608,134217728,2147483648]
def s18_QM : List Nat := [1,131072,524288,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 6 5 32 34636833 1073741823 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_4 : List (List Nat) := [[w5,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 108239772954168192
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s19_B s13_B s13_L (by decide +kernel)
def s19_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[7,8,9,11,15,23,24],[0,3,5,6,10,12,19,21,22,25,27,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [128,256,512,2048,32768,8388608,16777216]
def s19_QM : List Nat := [1,8,32,64,1024,4096,524288,2097152,4194304,33554432,134217728,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 4095 7 12 4096 (ofL [281543712968705,4097]) (ofL [1152921504606846975,16777215]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := [[w5,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [110560]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 12948974827238117120
def s20_R : List Nat := [0,1,2,3,4,5]
def s20_E : List (Nat × Nat × Nat) := [(0,28,29),(1,12,14),(2,8,12),(3,0,8),(4,13,29),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18446462603027742720,7,[0,2,3,5,1],false) := mkSlice (w := 16) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (14757395258967641292,6,[0,2,3,5,4],false) := mkSlice (w := 2) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (17361641481138401520,7,[0,5,3,1,4],false) := mkSlice (w := 4) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (12249977906276641280,7,[1,4,5,2],true) := mkSlice (w := 9) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (6148914691236517205,7,[3,5,2,1,4],false) := mkSlice (w := 0) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (12297829382473034410,8,[2,3,5,1,4],false) := mkSlice (w := 1) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (4294967295,5,[3,0,1,4,2],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (18374966859414961920,8,[4,1,5,2,0],true) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(18446462603027742720,7,[0,2,3,5,1],false),(14757395258967641292,6,[0,2,3,5,4],false),(17361641481138401520,7,[0,5,3,1,4],false),(12249977906276641280,7,[1,4,5,2],true),(6148914691236517205,7,[3,5,2,1,4],false),(12297829382473034410,8,[2,3,5,1,4],false),(4294967295,5,[3,0,1,4,2],false),(18374966859414961920,8,[4,1,5,2,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(3,5,4)]),(0,[(0,0,1),(0,3,4)]),(1,[(0,0,1),(3,5,4)]),(0,[(2,3,4),(0,0,1)]),(2,[(1,1,4),(3,0,4)]),(3,[(2,1,3),(1,2,3)]),(3,[(2,1,3),(1,1,2)]),(3,[(3,0,2),(1,2,3)]),(4,[(0,3,4),(2,2,3)]),(2,[(0,0,4),(1,5,3)]),(4,[(0,3,4),(0,2,3)]),(4,[(1,1,2)]),(0,[(3,1,4),(3,0,1)]),(0,[(2,3,4),(3,0,1)]),(3,[(3,1,3),(2,2,3)]),(0,[(2,3,4)]),(0,[]),(0,[(2,2,3),(2,3,4)]),(3,[(0,0,1),(1,0,2)]),(0,[(2,2,3),(1,5,4)]),(3,[(0,0,1),(2,0,2)]),(0,[(2,3,4),(1,5,0)]),(2,[(2,1,4),(3,5,3)]),(0,[(0,0,1)]),(5,[(0,0,4),(3,5,3)]),(4,[(3,3,4)]),(4,[(0,3,4)]),(4,[]),(4,[(2,3,4)]),(5,[(3,0,4),(2,0,3)]),(2,[(3,0,4)]),(5,[(3,0,4)]),(3,[(2,1,3)]),(4,[(3,1,4)]),(4,[(0,1,4)]),(5,[(3,0,4),(2,0,2)]),(2,[(3,0,4),(3,3,4)]),(3,[(2,1,3),(3,0,1)]),(3,[(2,1,3),(3,2,3)]),(0,[(0,0,1),(2,1,3)]),(4,[(3,1,2)]),(2,[(0,0,4)]),(2,[(3,0,4),(3,1,2)]),(0,[(0,0,1),(2,2,3)]),(3,[]),(4,[(2,0,1)]),(2,[(3,0,4),(3,1,4)]),(3,[(2,1,3),(2,1,2)]),(2,[]),(1,[(0,0,1)]),(4,[(0,3,4),(1,1,3)]),(4,[(3,1,3),(0,3,4)]),(4,[(3,1,2),(0,3,4)]),(4,[(2,0,1),(0,3,4)]),(5,[]),(3,[(0,0,2),(3,4,3)]),(4,[(0,1,3),(3,5,2)]),(2,[(0,1,3),(3,5,2)]),(3,[(0,0,2)]),(4,[(0,1,3),(3,5,0)]),(2,[(2,1,3)]),(3,[(3,2,3)]),(3,[(3,2,3),(0,0,2)]),(3,[(3,0,2)]),(2,[(3,1,2)]),(4,[(1,1,3),(0,5,4)]),(3,[(2,0,2),(3,2,3)]),(5,[(2,2,3),(1,5,0)]),(2,[(2,1,3),(1,5,0)]),(3,[(3,0,2),(1,4,3)]),(5,[(2,2,3),(3,5,0)]),(4,[(2,1,3),(3,5,2)]),(3,[(3,0,2),(3,4,3)]),(4,[(2,1,3),(3,5,0)]),(2,[(2,1,3),(3,5,2)]),(4,[(2,1,3),(3,5,4)]),(5,[(2,2,3),(3,5,4)]),(2,[(2,1,3),(3,5,4)]),(3,[(3,0,2),(3,4,1)]),(2,[(0,1,3)]),(2,[(1,1,3)]),(5,[(2,0,2),(3,0,3)]),(2,[(3,1,3)]),(2,[(1,1,4)]),(4,[(3,1,2),(2,0,1)]),(2,[(2,1,4)]),(3,[(3,2,3),(0,1,2)]),(3,[(3,2,3),(2,1,2)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(1,2,3)]),(4,[(2,0,1),(0,5,2)]),(3,[(1,1,2)]),(3,[(3,1,2)]),(3,[(0,1,2),(3,4,3)]),(2,[(0,1,4),(3,5,2)]),(3,[(0,1,2)]),(5,[(3,2,4),(1,5,3)]),(4,[(3,1,4),(1,5,3)]),(3,[(2,1,2),(1,4,0)]),(2,[(3,1,4),(1,5,3)]),(5,[(3,2,4),(3,5,3)]),(2,[(3,1,4),(3,5,3)]),(3,[(2,1,2),(3,4,0)]),(4,[(2,2,3)]),(2,[(0,0,4),(3,5,3)]),(5,[(2,0,4),(0,3,4)]),(4,[(0,2,3)]),(3,[(3,1,3)]),(0,[(3,0,1)]),(5,[(2,0,4),(0,2,4)]),(4,[(0,1,2)]),(0,[(3,0,1),(0,1,4)]),(3,[(3,1,3),(0,0,3)]),(2,[(0,0,4),(0,3,4)]),(3,[(3,1,3),(0,0,1)]),(0,[(3,0,1),(0,3,4)]),(0,[(3,0,1),(0,1,3)]),(3,[(3,1,3),(0,2,3)]),(2,[(0,0,4),(3,1,2)]),(0,[(2,2,3),(3,0,1)]),(3,[(0,0,3),(1,4,2)]),(1,[(0,0,4)]),(3,[(0,0,3),(3,4,2)]),(0,[(2,1,4)]),(3,[(0,0,1),(0,0,3)]),(3,[(3,0,3),(3,4,1)]),(0,[(1,1,4)]),(0,[(0,1,4)]),(3,[(0,0,1),(3,0,3)]),(0,[(0,3,4)]),(0,[(2,2,3)]),(0,[(3,1,4)]),(0,[(3,3,4)]),(3,[(0,0,1)]),(0,[(1,3,4)]),(5,[(0,3,4),(1,2,4)]),(0,[(0,3,4),(3,5,2)]),(0,[(2,2,3),(0,3,4)]),(3,[(1,0,2),(0,4,1)]),(5,[(2,2,3),(1,5,4)]),(3,[(3,0,2),(1,4,1)]),(3,[(0,2,3)]),(0,[(0,1,3),(3,5,2)]),(3,[(2,2,3)]),(0,[(2,1,3),(3,5,4)]),(0,[(2,2,3),(3,5,4)]),(6,[]),(1,[(3,1,4)]),(1,[]),(3,[(0,0,3),(3,4,1)]),(7,[(0,1,3),(1,5,2)]),(7,[]),(3,[(0,0,2),(0,4,3)]),(2,[(2,1,4),(1,5,3)]),(7,[(0,1,3),(3,5,2)]),(7,[(3,1,2),(0,1,3)]),(7,[(0,1,2),(0,1,3)]),(1,[(2,2,3)]),(7,[(3,2,3),(0,5,1)]),(7,[(0,1,3),(1,2,3)]),(3,[(3,0,3),(3,4,2)]),(2,[(2,3,4)]),(1,[(0,1,4)]),(1,[(1,2,3)]),(7,[(3,2,3),(2,5,1)]),(3,[(0,0,2),(0,4,1)]),(0,[(2,3,4),(0,3,4)]),(0,[(2,3,4),(3,5,1)]),(3,[(0,0,1),(3,4,2)]),(0,[(2,3,4),(3,5,2)]),(7,[(0,0,1),(1,5,2)]),(7,[(0,0,1),(2,5,2)]),(7,[(0,0,1),(1,1,2)]),(7,[(0,0,1),(2,1,2)]),(7,[(0,0,1),(1,0,2)]),(3,[(3,0,1),(3,4,3)]),(3,[(3,0,1),(3,4,2)]),(7,[(2,0,1),(2,5,2)]),(7,[(2,0,1),(1,1,2)]),(7,[(0,1,2)]),(7,[(0,1,2),(1,1,2)]),(7,[(3,1,2),(2,1,2)]),(7,[(0,1,2),(2,1,2)]),(5,[(3,2,3),(3,5,0)]),(3,[(2,0,2),(3,4,3)]),(5,[(3,2,3),(3,5,4)]),(3,[(2,0,2),(3,4,1)]),(1,[(3,0,1)]),(7,[(3,1,2),(3,5,3)]),(7,[(3,1,2),(1,2,3)]),(7,[(3,1,2),(3,0,1)]),(1,[(3,0,4)]),(0,[(2,3,4),(3,5,0)]),(7,[(3,1,2),(3,5,0)]),(7,[(3,1,2),(1,1,2)]),(4,[(3,1,4),(3,5,3)]),(7,[(2,0,2),(3,5,1)]),(5,[(0,0,4),(1,5,3)]),(3,[(0,1,3)]),(5,[(0,0,4),(3,5,2)]),(5,[(0,0,4),(1,5,2)]),(0,[(3,1,3),(3,0,1)]),(4,[(2,3,4),(3,5,2)]),(3,[(0,2,3),(0,4,1)]),(4,[(1,1,2),(0,5,4)]),(0,[(2,1,3)]),(3,[(0,1,3),(3,4,2)]),(2,[(2,1,4),(3,5,2)]),(0,[(3,1,3),(3,5,2)]),(0,[(1,1,3)]),(7,[(0,0,3),(1,5,2)]),(7,[(0,0,3),(2,5,2)]),(7,[(0,0,3),(1,2,3)]),(0,[(1,2,3)]),(7,[(0,2,3)]),(3,[(0,2,3),(3,4,1)]),(4,[(0,1,2),(3,5,0)]),(7,[(2,1,2),(0,2,3)]),(7,[(0,2,3),(1,2,3)]),(7,[(3,2,3),(2,2,3)]),(7,[(2,0,2),(1,5,1)]),(3,[(2,1,2),(3,4,3)]),(7,[(0,0,2),(1,0,2)]),(7,[(2,0,2),(3,0,2)]),(7,[(0,0,2)]),(7,[(0,0,2),(1,1,2)]),(4,[(0,1,4),(3,5,0)]),(5,[(0,3,4)]),(2,[(0,3,4)]),(2,[(3,3,4)]),(3,[(3,0,1)]),(5,[(3,3,4)]),(4,[(0,1,3)]),(5,[(0,2,3)]),(5,[(3,2,3)]),(5,[(2,2,3)]),(4,[(1,1,3)]),(5,[(1,2,3)]),(4,[(3,1,3)]),(4,[(2,1,3)]),(5,[(2,0,2)]),(5,[(0,2,4)]),(2,[(0,1,4)]),(2,[(3,1,4)]),(3,[(2,1,2)]),(5,[(3,2,4)]),(5,[(0,0,3)]),(3,[(0,0,3)]),(3,[(3,0,3)]),(5,[(2,0,3)]),(5,[(0,0,2)]),(0,[(0,1,3)]),(7,[(0,0,3),(0,5,1)]),(5,[(0,0,3),(3,5,4)]),(7,[(0,1,3),(3,5,0)]),(7,[(0,1,3)]),(5,[(0,0,2),(0,5,3)]),(7,[(0,1,3),(0,5,2)]),(5,[(0,0,3),(1,5,2)]),(5,[(2,0,2),(0,5,3)]),(5,[(0,0,3),(3,5,2)]),(5,[(0,0,3),(0,3,4)]),(7,[(0,0,1),(0,1,3)]),(2,[(1,3,4)]),(7,[(2,0,1),(0,1,3)]),(5,[(0,0,3),(0,2,3)]),(5,[(2,2,3),(0,0,3)]),(7,[(0,1,3),(3,2,3)]),(5,[(2,0,2),(0,0,3)]),(7,[(3,1,3)]),(5,[(2,0,3),(3,5,4)]),(7,[(3,1,3),(3,5,0)]),(5,[(2,0,3),(1,5,2)]),(7,[(3,1,3),(1,5,2)]),(5,[(2,0,3),(3,5,2)]),(7,[(3,1,3),(3,5,2)]),(7,[(0,0,1),(3,1,3)]),(5,[(2,0,3),(0,3,4)]),(7,[(0,1,2),(3,1,3)]),(5,[(2,0,3),(0,2,3)]),(7,[(0,0,3),(3,1,3)]),(5,[(2,0,3),(0,0,4)]),(7,[(0,0,1),(3,5,3)]),(7,[(0,0,1)]),(5,[(0,2,4),(0,5,3)]),(7,[(0,0,1),(0,5,2)]),(5,[(0,3,4),(1,5,2)]),(5,[(0,3,4),(2,5,2)]),(7,[(0,0,1),(3,5,2)]),(5,[(0,3,4),(3,5,2)]),(5,[(0,3,4),(1,2,3)]),(5,[(3,2,3),(0,3,4)]),(5,[(0,3,4),(0,0,4)]),(7,[(0,0,1),(0,0,3)]),(7,[(2,0,1)]),(7,[(0,0,1),(2,0,2)]),(5,[(3,2,4),(0,3,4)]),(5,[(3,3,4),(3,5,0)]),(7,[(2,0,1),(3,5,3)]),(5,[(3,3,4),(1,5,2)]),(7,[(2,0,1),(1,5,2)]),(5,[(3,3,4),(3,5,2)]),(7,[(2,0,1),(3,5,2)]),(7,[(2,0,1),(2,1,2)]),(5,[(3,2,3),(3,3,4)]),(7,[(2,1,2)]),(5,[(3,2,3),(0,2,3)]),(7,[(0,1,2),(3,5,3)]),(5,[(0,2,3),(3,5,0)]),(7,[(0,1,2),(3,5,0)]),(5,[(0,2,3),(3,5,4)]),(5,[(0,2,3),(1,2,3)]),(7,[(0,0,3)]),(7,[(3,2,3)]),(7,[(3,2,3),(0,1,2)]),(7,[(3,1,2)]),(7,[(2,0,2)]),(7,[(1,1,2)]),(5,[(1,2,3),(0,5,0)]),(7,[(1,1,2),(0,5,3)]),(7,[(2,0,2),(1,1,2)]),(5,[(1,2,3),(0,5,4)]),(7,[(1,1,2),(0,5,0)]),(7,[(2,1,2),(3,5,3)]),(7,[(2,1,2),(3,5,0)]),(5,[(3,2,3),(2,2,3)]),(7,[(2,1,2),(3,2,3)]),(5,[(0,0,4)]),(4,[(0,2,4)]),(7,[(2,0,2),(3,1,2)]),(5,[(0,3,4),(0,5,0)]),(7,[(0,0,3),(3,5,1)]),(5,[(2,0,3),(0,5,4)]),(5,[(0,2,4),(0,5,0)]),(7,[(0,0,3),(0,5,2)]),(5,[(3,2,4),(0,5,0)]),(7,[(0,0,3),(3,5,2)]),(0,[(3,1,3)]),(7,[(0,0,3),(3,2,3)]),(5,[(2,0,2),(0,0,4)]),(5,[(0,2,4),(0,0,4)]),(7,[(0,0,2),(0,0,3)]),(7,[(0,2,3),(1,5,1)]),(7,[(0,2,3),(3,5,1)]),(5,[(0,0,2),(3,5,3)]),(7,[(0,2,3),(3,2,3)]),(5,[(2,0,2),(0,0,2)]),(5,[(0,0,2),(3,5,4)]),(7,[(0,2,3),(3,5,0)]),(7,[(2,2,3)]),(7,[(2,0,2),(0,2,3)]),(5,[(2,0,2),(3,5,3)]),(7,[(3,2,3),(3,5,1)]),(7,[(3,2,3),(3,5,0)]),(7,[(3,2,3),(0,0,2)]),(7,[(3,2,3),(2,0,2)]),(7,[(1,2,3)]),(7,[(1,0,2)]),(7,[(3,0,2)]),(7,[(0,0,2),(1,5,1)]),(7,[(0,0,2),(3,5,1)]),(5,[(0,2,4),(3,5,3)]),(7,[(0,0,2),(3,5,3)]),(5,[(0,2,4),(3,5,0)]),(7,[(0,0,2),(2,0,2)]),(5,[(3,2,4),(0,2,4)]),(5,[(3,2,4),(3,5,0)]),(7,[(2,0,2),(3,5,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[8,9,10,14,15,24,26,27,29,31,32,34,35,38,42,44,45,46,48,49,52,53,55,56,60,63],[0,1,2,3,5,6,7,12,13,17,18,20,21,23,28,30,50,51,54,58,59,62])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [256,512,1024,16384,32768,16777216,67108864,134217728,536870912,2147483648,4294967296,17179869184,34359738368,274877906944,4398046511104,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,4503599627370496,9007199254740992,36028797018963968,72057594037927936,1152921504606846976,9223372036854775808]
def s20_QM : List Nat := [1,2,4,8,32,64,128,4096,8192,131072,262144,1048576,2097152,8388608,268435456,1073741824,1125899906842624,2251799813685248,18014398509481984,288230376151711744,576460752303423488,4611686018427387904]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 369 369 4194303 26 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,1099511889920,70368760954884,4503600701112576,288230444871204864,4398047559680,281475043819536,1024]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4294967295]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[149,147,48,16,54,27,44,152,64,131,158,130,23,41,15,122],[45,133,49,82,58,79,229,206,128,63,124,40,61,134,26,235],[306,135,180,101,234,60,215,241,243,70,76,96,197,314,142,244],[318,228,238,32,108,316,163,246,252,256,284,80,230,317,328,114],[247,313,97,194,225,236,2,189,242,251,295,30,109,270,89,102],[221,88,137,39,57,43,119,72,78,95,145,385,387,392,151,532],[162,396,77,232,250,1,3,389,390,143,564,371,379,380,381,382],[388,393,397,398,399,74,75,100,467,489,500,138,146,528,548,199],[210,233,239,240,329,374,377,378,383,384,391,17,19,400,407,408],[413,420,427,438,439,445,469,482,484,490,491,492,495,496,503,504],[507,513,529,547,553,568,370,373,386,24,405,406,409,410,411,412],[71,418,422,83,428,429,431,440,441,450,459,460,461,462,464,465],[473,479,480,481,488,494,132,501,505,506,509,515,530,155,540,563],[201,231,237,859,369,372,375,376,394,395,33,403,404,417,419,421],[423,434,435,436,437,442,446,448,449,451,112,456,458,463,466,468],[471,474,475,476,477,478,483,487,493,497,502,508,510,511,512,516],[517,518,519,520,533,534,157,546,550,559,560]]
def s20_d_4 : List (List Nat) := [[w23,w17,w292,w3,w1],[w10,w17,w77,w3,w1],[w10,w17,w25,w3,w1],[w10,w14,w17,w2,w35],[w6,w17,w104,w0,w1],[w6,w17,w25,w0,w1],[w17,w25,w92,w3,w1],[w40,w17,w25,w3,w1],[w17,w25,w3,w1,w293],[w17,w25,w0,w1,w35],[w93,w294,w3,w4,w1],[w10,w8,w20,w4,w35],[w15,w11,w295,w3,w1],[w15,w7,w171,w0,w1],[w73,w15,w2,w4,w35],[w15,w11,w7,w1,w35],[w6,w15,w11,w7,w1],[w172,w11,w3,w4,w1],[w15,w11,w16,w3,w1],[w15,w7,w74,w3,w1],[w15,w7,w34,w3,w1],[w60,w15,w7,w3,w1],[w9,w7,w0,w36,w35],[w5,w16,w0,w36,w35],[w173,w11,w16,w3,w1],[w5,w16,w0,w3,w296],[w297,w7,w34,w3,w1],[w298,w7,w0,w3,w1],[w44,w16,w34,w3,w1],[w5,w31,w20,w4,w35],[w6,w5,w16,w0,w135],[w6,w5,w65,w0,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 32 = s20_d_4.length := rfl
def s20_d_5_0 : List (List Nat) := [[w23,w17,w174,w0,w3,w1],[w17,w299,w2,w0,w4,w1],[w14,w17,w2,w0,w3,w175],[w17,w300,w0,w3,w4,w1],[w17,w301,w0,w3,w4,w1],[w17,w302,w0,w3,w4,w1],[w303,w17,w0,w3,w4,w1],[w304,w17,w2,w0,w4,w1],[w14,w17,w176,w2,w0,w3],[w17,w2,w0,w3,w1,w116],[w13,w23,w17,w0,w3,w1],[w10,w23,w17,w2,w3,w1],[w6,w23,w17,w2,w0,w1],[w51,w17,w2,w3,w4,w1],[w26,w17,w2,w0,w4,w1],[w61,w17,w2,w0,w3,w1],[w17,w2,w0,w3,w66,w1],[w305,w2,w0,w3,w4,w1],[w177,w2,w0,w3,w4,w1],[w17,w31,w2,w3,w4,w1],[w17,w47,w2,w0,w4,w1],[w17,w16,w2,w0,w3,w1],[w41,w10,w17,w2,w3,w1],[w10,w6,w17,w2,w4,w1],[w10,w14,w17,w2,w3,w1],[w62,w6,w17,w2,w4,w1],[w67,w6,w17,w2,w0,w1],[w6,w14,w17,w2,w0,w1],[w14,w17,w25,w0,w3,w1],[w17,w25,w0,w3,w1],[w14,w17,w20,w0,w3,w1],[w178,w8,w2,w3,w4,w1],[w117,w8,w2,w0,w4,w1],[w306,w2,w0,w3,w4,w1],[w8,w78,w2,w3,w4,w1],[w8,w118,w2,w0,w4,w1],[w179,w8,w2,w3,w4,w1],[w180,w8,w2,w0,w4,w1],[w51,w26,w8,w2,w4,w1],[w6,w51,w8,w2,w4,w1],[w181,w26,w8,w2,w4,w1],[w10,w26,w8,w2,w4,w1],[w94,w8,w0,w3,w4,w1],[w13,w93,w0,w3,w4,w1],[w13,w8,w16,w0,w3,w1],[w307,w2,w0,w3,w4,w1],[w308,w93,w0,w3,w4,w1],[w10,w93,w2,w3,w4,w1],[w6,w93,w2,w0,w4,w1],[w6,w8,w31,w2,w4,w1],[w8,w182,w47,w2,w4,w1],[w10,w8,w47,w2,w4,w1],[w177,w16,w2,w0,w3,w1],[w10,w8,w16,w2,w3,w1],[w6,w8,w16,w2,w0,w1],[w10,w8,w119,w2,w3,w1],[w10,w8,w77,w3,w4,w1],[w10,w8,w63,w3,w4,w1],[w10,w32,w8,w2,w4,w1],[w10,w8,w25,w3,w4,w1],[w10,w8,w20,w3,w4,w1],[w6,w309,w2,w0,w4,w1],[w6,w8,w95,w2,w4,w1],[w6,w8,w65,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 32) (nx := s20_x_4) (decHints s20_P 28 [3436521598036738271,18059157377300543227,18036740645828120589,4590571683147616176,1004654229816591600,10115780628385648]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 : List (List Nat) := [[w6,w183,w8,w2,w4,w1],[w62,w6,w8,w2,w4,w184],[w6,w8,w104,w0,w4,w1],[w6,w8,w96,w0,w4,w1],[w6,w185,w8,w2,w4,w1],[w6,w68,w8,w2,w4,w1],[w6,w8,w25,w0,w4,w1],[w6,w8,w20,w0,w4,w1],[w68,w32,w8,w2,w4,w1],[w186,w32,w8,w2,w4,w1],[w120,w8,w2,w3,w4,w1],[w120,w8,w20,w3,w4,w1],[w187,w15,w7,w0,w3,w1],[w15,w11,w188,w3,w4,w1],[w15,w2,w171,w0,w4,w1],[w189,w15,w7,w0,w3,w1],[w15,w190,w11,w3,w4,w1],[w15,w310,w2,w0,w4,w1],[w15,w311,w0,w3,w4,w1],[w312,w15,w0,w3,w4,w1],[w15,w2,w28,w3,w4,w191],[w313,w15,w2,w0,w4,w1],[w15,w192,w2,w28,w3,w4],[w15,w105,w2,w3,w4,w1],[w73,w15,w2,w3,w4,w1],[w15,w11,w7,w2,w3,w1],[w15,w11,w7,w3,w1],[w15,w11,w18,w3,w4,w1],[w27,w15,w11,w3,w4,w1],[w6,w15,w11,w2,w4,w1],[w15,w48,w7,w2,w3,w1],[w15,w7,w0,w3,w1,w22],[w13,w15,w7,w0,w3,w1],[w15,w7,w2,w28,w3,w1],[w6,w15,w7,w2,w0,w1],[w26,w15,w2,w0,w4,w1],[w15,w2,w74,w3,w4,w1],[w15,w2,w0,w3,w79,w1],[w15,w2,w34,w3,w4,w1],[w172,w2,w0,w3,w4,w1],[w193,w2,w0,w3,w4,w1],[w15,w31,w2,w3,w4,w1],[w15,w47,w2,w0,w4,w1],[w15,w16,w2,w0,w3,w1],[w60,w15,w2,w3,w4,w1],[w33,w15,w2,w28,w4,w1],[w6,w15,w2,w28,w4,w1],[w6,w15,w2,w106,w4,w1],[w136,w9,w2,w0,w4,w1],[w9,w7,w0,w3,w1,w36],[w9,w2,w0,w3,w194,w1],[w38,w9,w7,w0,w3,w1],[w314,w2,w0,w3,w4,w1],[w9,w137,w2,w0,w4,w1],[w75,w9,w11,w7,w3,w1],[w10,w9,w11,w7,w3,w1],[w6,w9,w11,w7,w0,w1],[w9,w11,w16,w0,w3,w1],[w6,w9,w2,w107,w0,w1],[w9,w7,w0,w3,w1,w80],[w195,w9,w2,w0,w4,w1],[w19,w9,w48,w7,w3,w1],[w6,w19,w9,w7,w0,w1],[w117,w9,w7,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 32) (nx := s20_x_4) (decHints s20_P 32 [10380225398794681455,16087977175550260031,18261818305294957312,18230817307556327186,3410333431043469139,13691188964288878332,3379873969395]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_2 : List (List Nat) := [[w13,w9,w7,w0,w3,w57],[w9,w78,w7,w2,w3,w1],[w9,w118,w7,w2,w0,w1],[w13,w52,w9,w7,w0,w3],[w26,w9,w7,w2,w0,w1],[w9,w7,w74,w0,w3,w1],[w6,w9,w7,w0,w1,w22],[w9,w7,w34,w0,w3,w1],[w13,w6,w9,w7,w0,w1],[w60,w9,w7,w0,w3,w1],[w33,w9,w7,w2,w0,w1],[w45,w6,w9,w7,w0,w1],[w86,w6,w9,w7,w0,w1],[w94,w9,w0,w3,w4,w1],[w6,w9,w2,w0,w79,w1],[w13,w9,w16,w0,w3,w1],[w315,w2,w0,w3,w4,w1],[w6,w196,w2,w0,w4,w1],[w193,w31,w2,w3,w4,w1],[w6,w9,w31,w2,w4,w1],[w6,w9,w16,w2,w0,w1],[w6,w316,w2,w0,w4,w1],[w6,w9,w95,w2,w4,w1],[w6,w9,w65,w2,w0,w1],[w6,w9,w2,w0,w197,w1],[w5,w2,w0,w4,w198,w35],[w10,w81,w43,w2,w3,w1],[w317,w5,w2,w0,w3,w4],[w199,w43,w2,w0,w3,w1],[w5,w7,w0,w4,w36,w35],[w23,w5,w0,w4,w36,w35],[w318,w5,w0,w3,w4,w1],[w5,w16,w0,w3,w1,w36],[w27,w5,w0,w4,w36,w35],[w43,w2,w0,w3,w200,w1],[w38,w5,w16,w0,w3,w1],[w10,w5,w11,w18,w4,w35],[w43,w11,w16,w0,w3,w1],[w108,w11,w16,w0,w3,w1],[w201,w11,w16,w0,w3,w1],[w5,w319,w16,w0,w3,w1],[w169,w5,w16,w0,w3,w1],[w5,w11,w16,w92,w3,w1],[w10,w5,w11,w16,w3,w1],[w5,w11,w16,w0,w1,w35],[w6,w5,w11,w16,w0,w1],[w10,w5,w11,w119,w3,w1],[w6,w5,w11,w65,w0,w1],[w5,w7,w12,w3,w1,w80],[w43,w2,w0,w3,w202,w1],[w19,w5,w69,w12,w3,w1],[w19,w52,w5,w12,w3,w1],[w5,w7,w132,w12,w3,w1],[w19,w37,w7,w12,w3,w1],[w19,w109,w7,w12,w3,w1],[w19,w5,w7,w12,w1,w35],[w6,w19,w5,w7,w12,w1],[w46,w19,w109,w3,w4,w1],[w5,w2,w12,w3,w203,w1],[w320,w5,w2,w0,w3,w4],[w44,w2,w204,w3,w4,w1],[w44,w78,w2,w3,w4,w1],[w321,w78,w2,w3,w4,w1],[w322,w78,w2,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_2 : LevelN true s20_T 5 s20_d_5_2 := levelStep_fast (nl := 32) (nx := s20_x_4) (decHints s20_P 18 [1215922404975834431,17451436410176214514,18275414933300525858,7706536961957666]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_3 : List (List Nat) := [[w14,w5,w7,w0,w22,w35],[w44,w7,w34,w3,w4,w1],[w5,w7,w12,w34,w3,w1],[w46,w37,w7,w0,w3,w1],[w109,w7,w0,w110,w3,w1],[w5,w205,w2,w12,w3,w1],[w6,w5,w323,w2,w4,w1],[w5,w16,w20,w0,w3,w1],[w44,w7,w2,w53,w3,w1],[w23,w44,w34,w3,w4,w1],[w44,w18,w34,w3,w4,w1],[w26,w5,w96,w0,w4,w1],[w44,w206,w2,w3,w4,w1],[w94,w44,w0,w3,w4,w1],[w94,w43,w0,w3,w4,w1],[w6,w5,w324,w0,w4,w1],[w207,w43,w2,w0,w3,w1],[w6,w325,w5,w0,w4,w1],[w5,w16,w34,w0,w3,w1],[w27,w44,w34,w3,w4,w1],[w13,w43,w16,w0,w3,w1],[w45,w5,w16,w0,w3,w1],[w5,w16,w0,w326,w3,w1],[w13,w108,w16,w0,w3,w1],[w13,w201,w16,w0,w3,w1],[w13,w44,w16,w0,w3,w1],[w13,w6,w5,w65,w0,w1],[w46,w5,w31,w3,w4,w1],[w327,w31,w2,w3,w4,w1],[w6,w138,w31,w2,w4,w1],[w5,w31,w20,w3,w4,w1],[w14,w5,w31,w2,w4,w35],[w5,w47,w20,w0,w4,w1],[w46,w5,w16,w0,w3,w1],[w173,w16,w2,w0,w3,w1],[w6,w108,w16,w2,w0,w1],[w45,w6,w5,w16,w0,w1],[w27,w5,w20,w0,w4,w35],[w139,w37,w2,w0,w4,w1],[w10,w37,w2,w3,w4,w58],[w37,w77,w0,w3,w4,w1],[w37,w63,w0,w3,w4,w1],[w37,w2,w140,w0,w4,w1],[w328,w5,w0,w3,w4,w1],[w329,w5,w2,w0,w3,w4],[w109,w77,w0,w3,w4,w1],[w109,w63,w0,w3,w4,w1],[w5,w63,w0,w4,w1,w35],[w6,w5,w63,w0,w4,w1],[w10,w5,w2,w12,w21,w35],[w6,w5,w330,w0,w4,w1],[w10,w87,w43,w2,w3,w1],[w33,w5,w95,w2,w4,w1],[w33,w5,w2,w331,w0,w1],[w33,w5,w25,w0,w4,w1],[w33,w5,w20,w0,w4,w1],[w5,w20,w28,w0,w4,w35],[w5,w332,w0,w3,w4,w1],[w38,w5,w119,w0,w3,w1],[w10,w5,w20,w0,w4,w35],[w6,w5,w333,w0,w4,w1],[w45,w6,w5,w65,w0,w1],[w6,w334,w95,w2,w4,w1],[w6,w335,w65,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_3 : LevelN true s20_T 5 s20_d_5_3 := levelStep_fast (nl := 32) (nx := s20_x_4) (decHints s20_P 21 [7132576868085202591,8355603234617030463,4581275997407803455,17455865287545982456,37]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_4 : List (List Nat) := [[w6,w5,w104,w0,w4,w141],[w6,w5,w96,w0,w4,w141],[w44,w2,w208,w3,w4,w1],[w32,w5,w336,w2,w4,w1],[w32,w5,w65,w2,w0,w1],[w44,w2,w53,w3,w21,w1],[w5,w337,w0,w3,w4,w1],[w44,w25,w53,w3,w4,w1],[w44,w20,w53,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_4 : LevelN true s20_T 5 s20_d_5_4 := levelStep_fast (nl := 32) (nx := s20_x_4) (decHints s20_P 0 []) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := ((s20_d_5_0 ++ s20_d_5_1) ++ (s20_d_5_2 ++ (s20_d_5_3 ++ s20_d_5_4)))
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append (LevelN_append s20_l_5_0 s20_l_5_1) (LevelN_append s20_l_5_2 (LevelN_append s20_l_5_3 s20_l_5_4)))
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 265 = s20_d_5.length := by decide +kernel
def s20_d_6_0 : List (List Nat) := [[w338,w17,w2,w0,w3,w4,w1],[w17,w2,w339,w0,w3,w4,w1],[w340,w17,w2,w0,w3,w4,w1],[w17,w174,w2,w0,w3,w4,w1],[w341,w17,w2,w0,w3,w4,w1],[w17,w2,w0,w3,w4,w1,w175],[w342,w17,w2,w0,w3,w4,w1],[w17,w176,w2,w0,w3,w4,w1],[w23,w17,w2,w0,w3,w1],[w17,w18,w2,w0,w3,w4,w1],[w17,w2,w0,w3,w4,w1,w22],[w13,w17,w2,w0,w3,w4,w1],[w27,w17,w2,w0,w3,w4,w1],[w10,w17,w2,w3,w4,w1],[w6,w17,w2,w0,w4,w1],[w14,w17,w2,w0,w3,w1],[w8,w69,w2,w0,w3,w4,w1],[w8,w2,w0,w3,w4,w1,w57],[w59,w8,w2,w0,w3,w4,w1],[w52,w8,w2,w0,w3,w4,w1],[w8,w7,w0,w3,w4,w1,w22],[w13,w8,w7,w0,w3,w4,w1],[w10,w8,w7,w2,w3,w4,w1],[w6,w8,w7,w2,w0,w4,w1],[w14,w8,w7,w2,w0,w3,w1],[w8,w2,w0,w3,w4,w1,w116],[w8,w2,w142,w0,w3,w4,w1],[w13,w23,w8,w0,w3,w4,w1],[w10,w23,w8,w2,w3,w4,w1],[w6,w23,w8,w2,w0,w4,w1],[w13,w8,w18,w0,w3,w4,w1],[w51,w8,w18,w2,w3,w4,w1],[w51,w8,w2,w3,w4,w1],[w26,w8,w18,w2,w0,w4,w1],[w26,w8,w2,w0,w4,w1],[w61,w8,w2,w0,w3,w4,w1],[w8,w18,w0,w3,w4,w1,w22],[w10,w8,w18,w2,w3,w4,w1],[w6,w8,w18,w2,w0,w4,w1],[w10,w8,w2,w3,w4,w1,w22],[w6,w8,w2,w0,w4,w1,w22],[w8,w2,w0,w3,w79,w4,w1],[w8,w2,w0,w3,w66,w4,w1],[w13,w27,w8,w0,w3,w4,w1],[w13,w10,w8,w2,w3,w4,w1],[w13,w6,w8,w2,w0,w4,w1],[w93,w2,w0,w3,w4,w1],[w8,w31,w2,w3,w4,w1],[w8,w47,w2,w0,w4,w1],[w8,w16,w2,w0,w3,w4,w1],[w8,w16,w2,w0,w3,w1],[w10,w27,w8,w2,w3,w4,w1],[w6,w27,w8,w2,w0,w4,w1],[w38,w10,w8,w2,w3,w4,w1],[w10,w8,w2,w121,w3,w4,w1],[w143,w10,w8,w2,w3,w4,w1],[w10,w8,w70,w2,w3,w4,w1],[w41,w10,w8,w2,w3,w4,w1],[w10,w8,w2,w3,w88,w4,w1],[w10,w6,w8,w2,w4,w1],[w10,w8,w2,w3,w21,w4,w1],[w10,w14,w8,w2,w3,w4,w1],[w45,w6,w8,w2,w0,w4,w1],[w6,w8,w2,w97,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 326 [13478992269667799263,16076655560619932753,1215692596044741904,17661714760094644447,13401110648876461993,17661932434194751259,4759736423498339764,1130680924079258383,2368806491590203899,17663363015456567541,2368651460450664973,13641277119259423733,13479022656668820721,139945663642141425,12897516704140678463,9367293032513544415,2591855855297228831,2519237185890558175,11502771781209683999,2259500134076097022,2368790024685564922,17816052534492472058,16288949479216267184,13772253891208814815,16136975787835519409,17441867686111739424,11741326092145731119,1942752324213707231,3521563889008435067,14193011972190178803,1439514742152950299,3888630538200937023,16078540123485036356,17745861695999572016,13381998925044735889,17473845596370701817,17473716605220179874,17384140053272060685,2598002349640482562,3452323524038752180,13237558008315383281,6056765902261132791,17339385523738001631,6340721137603793933,9205905384647292223,4250324461267369654,17379204455818750527,18104385804061978547,8895448395372362826,8285813343520275743,16117075734676633391,8644694007445766305,12655667455452163995,9952376081200447733,18059961833753196575,17420425313251184519,5827452369040786701,7281748160397250036,2266733338732001663,12817116446024660406,41456]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w86,w6,w8,w2,w0,w4,w1],[w6,w8,w76,w2,w0,w4,w1],[w62,w6,w8,w2,w4,w1],[w67,w6,w8,w2,w0,w4,w1],[w6,w8,w2,w0,w111,w4,w1],[w6,w8,w2,w0,w21,w4,w1],[w6,w14,w8,w2,w0,w4,w1],[w89,w8,w2,w0,w3,w4,w1],[w68,w8,w2,w3,w21,w4,w1],[w68,w8,w2,w3,w4,w1],[w32,w8,w2,w0,w21,w4,w1],[w32,w8,w2,w0,w4,w1],[w14,w8,w2,w0,w3,w21,w1],[w14,w8,w25,w0,w3,w4,w1],[w8,w25,w0,w3,w4,w1],[w14,w8,w20,w0,w3,w4,w1],[w8,w20,w2,w0,w3,w4,w1],[w8,w20,w0,w3,w4,w1],[w187,w15,w2,w0,w3,w4,w1],[w15,w2,w188,w0,w3,w4,w1],[w189,w15,w2,w0,w3,w4,w1],[w15,w190,w2,w0,w3,w4,w1],[w343,w15,w2,w0,w3,w4,w1],[w15,w2,w0,w3,w4,w1,w191],[w344,w15,w2,w0,w3,w4,w1],[w15,w192,w2,w0,w3,w4,w1],[w15,w11,w2,w3,w4,w1],[w15,w7,w2,w0,w3,w1],[w15,w18,w2,w0,w3,w4,w1],[w15,w2,w0,w3,w4,w1,w22],[w13,w15,w2,w0,w3,w4,w1],[w27,w15,w2,w0,w3,w4,w1],[w15,w2,w28,w3,w4,w1],[w6,w15,w2,w0,w4,w1],[w9,w105,w2,w0,w3,w4,w1],[w9,w2,w0,w3,w4,w1,w36],[w38,w9,w2,w0,w3,w4,w1],[w73,w9,w2,w0,w3,w4,w1],[w9,w11,w7,w2,w0,w3,w1],[w9,w11,w7,w0,w3,w1],[w9,w11,w18,w0,w3,w4,w1],[w27,w9,w11,w0,w3,w4,w1],[w10,w9,w11,w2,w3,w4,w1],[w6,w9,w11,w2,w0,w4,w1],[w9,w2,w107,w0,w3,w1],[w9,w2,w0,w3,w4,w1,w80],[w9,w2,w209,w0,w3,w4,w1],[w19,w9,w7,w0,w3,w1],[w19,w9,w18,w0,w3,w4,w1],[w6,w19,w9,w2,w0,w4,w1],[w9,w48,w7,w2,w0,w3,w1],[w75,w9,w7,w2,w0,w3,w1],[w9,w69,w7,w2,w0,w3,w1],[w9,w7,w2,w0,w3,w1,w57],[w59,w9,w7,w2,w0,w3,w1],[w52,w9,w7,w2,w0,w3,w1],[w9,w7,w18,w2,w0,w3,w1],[w9,w7,w0,w3,w1,w22],[w13,w9,w7,w2,w0,w3,w1],[w13,w9,w7,w0,w3,w1],[w9,w7,w2,w28,w0,w3,w1],[w10,w9,w7,w2,w0,w3,w1],[w6,w9,w7,w2,w0,w1],[w13,w9,w18,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 389 [7707462718535467807,18109220001653870815,15707237044564309261,17936144415257720751,9193527303623204762,17603867140219364092,2270361967910708493,15563911895384919544,18023138584971836079,13204451803308892065,18099882201611040695,16103600699378443789,6980465057104917344,14677758028828874227,12817035607316560072,18050218348279893500,6980445342076466701,13429979466133644793,1296950791687769586,15776872327997874077,18352080580708900108,6980345594772409373,18001649727825638078,12662703059569175581,16072220826496316093,18424217278122555841,2950263334402822138,1292848769876556383,18410505208753877695,17541765976158375744,3967095193050844984,645351328373800255,2157993189115719903,2158507746493800301,17852160534878982029,17680288670323097361,17996115794733259805,18068273539683770171,1005062159209551629,13391971979128901479,16128510801793672629,2263334925582071920,1005072785362783227,13068916142737440663,8133391104564387684,11533149102418893819,9169603722978849807,8133455907178984255,1007890702473872893,15496316286517120983,1800981540005019199,4680451945922137931,504227129264911375,17632920754957579819,17402154477054326541,4682212271740373766,8067628133528994015,14699665247116930033,12928968049292160107,16087125515164978672,13780798527048434417,4103395948195137200,18155053206742294347,12831000765460963147,3521589568660092596,16087154687443596083,17622360001991717904,4322768726916022251,17635356542898179915,14037595849426420493,17986601817543145058,85277497454563]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_2 : List (List Nat) := [[w51,w9,w2,w0,w3,w4,w1],[w26,w9,w18,w2,w0,w4,w1],[w26,w9,w2,w0,w4,w1],[w9,w18,w0,w3,w4,w1,w22],[w6,w9,w18,w2,w0,w4,w1],[w9,w2,w74,w0,w3,w4,w1],[w6,w9,w2,w0,w4,w1,w22],[w9,w2,w0,w3,w79,w1],[w9,w2,w34,w0,w3,w4,w1],[w13,w27,w9,w0,w3,w4,w1],[w13,w6,w9,w2,w0,w4,w1],[w196,w2,w0,w3,w4,w1],[w9,w31,w2,w0,w3,w4,w1],[w9,w31,w2,w3,w4,w1],[w9,w47,w2,w0,w4,w1],[w9,w16,w2,w0,w3,w1],[w6,w27,w9,w2,w0,w4,w1],[w60,w9,w2,w0,w3,w4,w1],[w10,w9,w2,w28,w3,w4,w1],[w33,w9,w2,w28,w0,w4,w1],[w33,w9,w2,w0,w4,w1],[w6,w9,w2,w28,w0,w4,w1],[w9,w70,w2,w0,w3,w4,w1],[w10,w6,w9,w2,w0,w4,w1],[w45,w6,w9,w2,w0,w4,w1],[w6,w9,w2,w97,w0,w4,w1],[w86,w6,w9,w2,w0,w4,w1],[w6,w9,w76,w2,w0,w4,w1],[w62,w6,w9,w2,w0,w4,w1],[w6,w9,w2,w106,w0,w4,w1],[w75,w5,w11,w2,w3,w4,w1],[w81,w5,w48,w2,w0,w3,w1],[w46,w5,w48,w0,w3,w4,w1],[w75,w5,w48,w2,w3,w4,w1],[w5,w2,w0,w3,w4,w1,w198],[w345,w5,w2,w0,w3,w4,w1],[w10,w5,w48,w2,w3,w4,w1],[w6,w5,w48,w2,w0,w4,w1],[w81,w5,w11,w7,w0,w3,w1],[w5,w2,w0,w3,w4,w1,w346],[w347,w5,w2,w0,w3,w4,w1],[w81,w5,w7,w2,w0,w3,w1],[w10,w81,w5,w2,w3,w4,w1],[w6,w81,w5,w2,w0,w4,w1],[w51,w5,w11,w2,w3,w4,w1],[w136,w5,w11,w2,w0,w4,w1],[w5,w105,w2,w0,w3,w4,w36],[w136,w5,w2,w0,w4,w1],[w199,w5,w2,w0,w3,w4,w1],[w38,w5,w2,w0,w3,w4,w36],[w5,w11,w18,w0,w3,w4,w36],[w10,w5,w11,w2,w3,w4,w36],[w5,w7,w0,w3,w4,w1,w36],[w23,w5,w0,w3,w4,w1,w36],[w5,w18,w2,w0,w3,w4,w36],[w5,w18,w0,w3,w4,w1,w36],[w13,w5,w2,w0,w3,w4,w36],[w27,w5,w0,w3,w4,w1,w36],[w6,w5,w2,w0,w4,w1,w36],[w5,w2,w0,w3,w194,w4,w1],[w5,w11,w2,w34,w3,w4,w1],[w38,w73,w5,w2,w0,w3,w4],[w38,w5,w70,w0,w3,w4,w1],[w38,w5,w2,w34,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_2 : LevelN true s20_T 6 s20_d_6_2 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 165 [12902239430255325407,2087171900353131711,3963096985251080971,4930630089053278927,5113203151868059443,5012338149502546383,9286223743439396683,7779263951398776317,2254979519373505919,16999817528905518332,18104272573898312550,5469044758233530291,6700546167261150495,10722984906604076955,13791404118264640975,6265584444685547114,16136950034037866031,6876140870830257232,207052938669948145,18037161788898750969,18015206780578018573,5264131958967759345,16083185951336760031,16107397981278796802,16085668149339224464,3674658980594843138,17884622736105357903,295282013371]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_3 : List (List Nat) := [[w5,w2,w0,w3,w200,w4,w1],[w38,w5,w7,w0,w3,w4,w1],[w38,w23,w5,w0,w3,w4,w1],[w38,w5,w18,w0,w3,w4,w1],[w38,w27,w5,w0,w3,w4,w1],[w38,w6,w5,w2,w0,w4,w1],[w5,w137,w11,w2,w0,w4,w1],[w73,w5,w11,w18,w0,w3,w4],[w10,w73,w5,w11,w2,w3,w4],[w5,w137,w2,w0,w4,w1],[w5,w348,w2,w0,w3,w4,w1],[w13,w73,w5,w2,w0,w3,w4],[w75,w5,w11,w7,w3,w4,w1],[w5,w11,w69,w0,w3,w4,w1],[w52,w5,w11,w0,w3,w4,w1],[w10,w5,w11,w7,w3,w4,w1],[w6,w5,w11,w7,w0,w4,w1],[w14,w5,w11,w7,w0,w3,w1],[w5,w11,w142,w0,w3,w4,w1],[w10,w23,w5,w11,w3,w4,w1],[w6,w23,w5,w11,w0,w4,w1],[w26,w5,w11,w2,w0,w4,w1],[w51,w5,w11,w18,w3,w4,w1],[w26,w5,w11,w18,w0,w4,w1],[w61,w5,w11,w0,w3,w4,w1],[w10,w5,w11,w18,w3,w4,w1],[w6,w5,w11,w18,w0,w4,w1],[w5,w11,w16,w0,w3,w4,w1],[w5,w11,w16,w0,w3,w1],[w10,w27,w5,w11,w3,w4,w1],[w6,w27,w5,w11,w0,w4,w1],[w10,w5,w31,w2,w3,w4,w1],[w10,w5,w11,w121,w3,w4,w1],[w10,w5,w11,w70,w3,w4,w1],[w10,w6,w5,w11,w2,w4,w1],[w349,w6,w5,w2,w0,w4,w1],[w6,w5,w350,w2,w0,w4,w1],[w351,w6,w5,w2,w0,w4,w1],[w6,w5,w352,w2,w0,w4,w1],[w6,w5,w11,w97,w0,w4,w1],[w6,w5,w11,w76,w0,w4,w1],[w62,w6,w5,w11,w2,w4,w1],[w5,w2,w0,w3,w4,w353,w1],[w354,w5,w2,w0,w3,w4,w1],[w68,w5,w11,w2,w3,w4,w1],[w32,w5,w11,w2,w0,w4,w1],[w5,w355,w2,w0,w3,w4,w1],[w5,w210,w2,w0,w3,w4,w1],[w5,w11,w20,w0,w3,w4,w1],[w5,w2,w0,w3,w4,w1,w356],[w357,w5,w2,w0,w3,w4,w1],[w6,w5,w2,w107,w0,w4,w1],[w14,w5,w2,w107,w0,w3,w1],[w5,w7,w0,w3,w4,w1,w80],[w5,w18,w0,w3,w4,w1,w80],[w5,w2,w12,w3,w4,w1,w80],[w6,w5,w2,w0,w4,w1,w80],[w5,w2,w0,w3,w202,w4,w1],[w195,w5,w2,w0,w4,w1],[w358,w5,w2,w0,w3,w4,w1],[w19,w5,w48,w7,w3,w4,w1],[w19,w5,w69,w0,w3,w4,w1],[w19,w52,w5,w0,w3,w4,w1],[w19,w5,w7,w12,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_3 : LevelN true s20_T 6 s20_d_6_3 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 124 [2662456400255587039,16099838678542840879,3224300606158666608,18055176135405833986,16571215890772634769,1359930054618102479,3310149796524684024,3311323814072344465,15072971394033070001,16108196340147557087,11471497219026243090,17884638067932423602,310784249607750189,6993510156166171426,14952831621456274143,11592225828897945468,17901607368208101553,17802154485165875469,13624002353624497459,3816922877931683279,2532844255]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_4 : List (List Nat) := [[w6,w19,w5,w7,w0,w4,w1],[w14,w19,w5,w7,w0,w3,w1],[w5,w18,w0,w359,w3,w4,w1],[w19,w26,w5,w18,w0,w4,w1],[w19,w61,w5,w0,w3,w4,w1],[w19,w5,w18,w12,w3,w4,w1],[w6,w19,w5,w18,w0,w4,w1],[w19,w37,w2,w12,w3,w4,w1],[w46,w19,w5,w12,w3,w4,w1],[w6,w19,w5,w2,w12,w4,w1],[w19,w5,w2,w12,w3,w21,w1],[w6,w360,w5,w2,w0,w4,w1],[w361,w6,w5,w2,w0,w4,w1],[w6,w19,w5,w76,w0,w4,w1],[w5,w2,w0,w3,w4,w203,w1],[w32,w19,w5,w2,w0,w4,w1],[w362,w5,w2,w0,w3,w4,w1],[w19,w5,w20,w0,w3,w4,w1],[w75,w5,w7,w2,w12,w3,w1],[w5,w2,w0,w3,w4,w1,w363],[w364,w5,w2,w0,w3,w4,w1],[w6,w75,w5,w2,w0,w4,w1],[w117,w5,w7,w2,w0,w4,w1],[w61,w5,w7,w2,w0,w3,w1],[w5,w69,w2,w0,w3,w4,w57],[w178,w5,w2,w0,w3,w4,w1],[w117,w5,w2,w0,w4,w1],[w5,w69,w2,w12,w0,w3,w1],[w59,w5,w2,w0,w3,w4,w57],[w13,w5,w7,w0,w3,w4,w57],[w14,w5,w7,w2,w0,w3,w57],[w5,w18,w2,w0,w3,w4,w57],[w13,w5,w2,w0,w3,w4,w57],[w5,w2,w365,w0,w3,w4,w1],[w6,w5,w2,w0,w4,w1,w57],[w5,w7,w2,w0,w3,w66,w1],[w59,w52,w5,w2,w0,w3,w4],[w59,w5,w20,w0,w3,w4,w1],[w5,w2,w204,w0,w3,w4,w1],[w59,w5,w2,w0,w3,w66,w1],[w59,w6,w5,w2,w0,w4,w1],[w5,w78,w7,w2,w3,w4,w1],[w5,w118,w7,w2,w0,w4,w1],[w13,w52,w5,w7,w0,w3,w4],[w14,w52,w5,w7,w2,w0,w3],[w5,w78,w2,w0,w3,w4,w1],[w5,w78,w2,w3,w4,w1],[w5,w118,w2,w0,w4,w1],[w13,w52,w5,w2,w0,w3,w4],[w52,w5,w2,w12,w0,w3,w1],[w26,w5,w7,w2,w0,w4,w1],[w5,w7,w12,w0,w3,w1,w22],[w5,w7,w74,w0,w3,w4,w1],[w6,w5,w7,w0,w4,w1,w22],[w14,w5,w7,w0,w3,w1,w22],[w5,w7,w34,w0,w3,w4,w1],[w13,w5,w7,w0,w3,w66,w1],[w13,w5,w7,w12,w0,w3,w1],[w13,w6,w5,w7,w0,w4,w1],[w13,w14,w5,w7,w0,w3,w1],[w37,w7,w2,w12,w0,w3,w1],[w5,w7,w12,w0,w110,w3,w1],[w46,w5,w7,w12,w0,w3,w1],[w5,w7,w2,w0,w3,w1,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_4 : LevelN true s20_T 6 s20_d_6_4 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 98 [16106825759004750191,2512777484210123936,16107246878356762522,2359799047555851680,17830419162312484594,2819097195832088861,16123500143256225903,2157311414226601888,17343157604099153711,17915565595379622445,16112205948546812429,17532270871237753504,8069320044010594248,3665669709785728499,3678865435251394290,14984305752758540529,1072226561633789]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_5 : List (List Nat) := [[w41,w5,w7,w2,w0,w3,w1],[w10,w5,w7,w2,w12,w3,w1],[w6,w5,w7,w2,w12,w0,w1],[w5,w2,w0,w366,w3,w4,w1],[w367,w5,w2,w0,w3,w4,w1],[w60,w5,w7,w0,w3,w4,w1],[w33,w5,w7,w2,w0,w4,w1],[w87,w5,w7,w2,w0,w3,w1],[w5,w205,w2,w0,w3,w4,w1],[w5,w368,w2,w0,w3,w4,w1],[w369,w6,w5,w2,w0,w4,w1],[w6,w5,w370,w2,w0,w4,w1],[w371,w6,w5,w2,w0,w4,w1],[w6,w5,w372,w2,w0,w4,w1],[w45,w6,w5,w7,w0,w4,w1],[w86,w6,w5,w7,w0,w4,w1],[w67,w6,w5,w7,w2,w0,w1],[w6,w14,w5,w7,w2,w0,w1],[w14,w5,w16,w2,w0,w3,w1],[w14,w5,w7,w25,w0,w3,w1],[w14,w5,w7,w20,w0,w3,w1],[w5,w7,w2,w53,w0,w3,w1],[w5,w2,w0,w3,w4,w1,w373],[w374,w5,w2,w0,w3,w4,w1],[w10,w5,w144,w2,w3,w4,w1],[w6,w5,w144,w2,w0,w4,w1],[w5,w2,w375,w0,w3,w4,w1],[w6,w5,w2,w0,w4,w1,w116],[w179,w5,w2,w0,w3,w4,w1],[w180,w5,w2,w0,w4,w1],[w13,w376,w5,w0,w3,w4,w1],[w23,w5,w34,w0,w3,w4,w1],[w13,w6,w23,w5,w0,w4,w1],[w5,w2,w0,w377,w3,w4,w1],[w60,w23,w5,w0,w3,w4,w1],[w33,w23,w5,w2,w0,w4,w1],[w378,w5,w2,w0,w3,w4,w1],[w6,w379,w5,w2,w0,w4,w1],[w380,w6,w5,w2,w0,w4,w1],[w45,w6,w23,w5,w0,w4,w1],[w13,w26,w5,w2,w0,w4,w1],[w5,w18,w34,w0,w3,w4,w1],[w13,w61,w5,w0,w3,w4,w1],[w51,w26,w5,w2,w0,w4,w1],[w381,w5,w2,w0,w3,w4,w1],[w5,w2,w382,w0,w3,w4,w1],[w51,w5,w2,w12,w3,w4,w1],[w6,w51,w5,w2,w0,w4,w1],[w45,w26,w5,w18,w0,w4,w1],[w26,w61,w5,w2,w0,w4,w1],[w45,w26,w5,w2,w0,w4,w1],[w181,w26,w5,w2,w0,w4,w1],[w26,w5,w383,w2,w0,w4,w1],[w384,w26,w5,w2,w0,w4,w1],[w26,w5,w2,w385,w0,w4,w1],[w26,w5,w2,w12,w0,w4,w1],[w10,w26,w5,w2,w0,w4,w1],[w14,w26,w5,w2,w0,w4,w1],[w5,w206,w2,w0,w3,w4,w1],[w61,w5,w0,w3,w4,w1,w22],[w6,w61,w5,w2,w0,w4,w1],[w94,w5,w0,w3,w4,w1],[w5,w18,w74,w0,w3,w4,w1],[w5,w2,w0,w386,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_5 : LevelN true s20_T 6 s20_d_6_5 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 91 [1005482354323697136,4973504409810434131,13406636989020499987,14559568628939724379,11592008089898454521,751821836282165502,12744907680564247151,2241400566128834288,16110225764676235767,12911243647723565744,17884039582487802032,11637120077687389253,11709248749522662111,17316071237678397215,2248104479628123959,9297]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_6 : List (List Nat) := [[w46,w5,w18,w0,w3,w4,w1],[w45,w6,w5,w18,w0,w4,w1],[w86,w6,w5,w18,w0,w4,w1],[w5,w2,w387,w0,w3,w4,w1],[w388,w5,w2,w0,w3,w4,w1],[w5,w2,w12,w0,w3,w79,w1],[w33,w5,w2,w0,w4,w1,w22],[w5,w70,w0,w3,w4,w1,w22],[w10,w5,w2,w74,w3,w4,w1],[w207,w5,w2,w0,w3,w4,w1],[w6,w5,w2,w74,w0,w4,w1],[w6,w5,w76,w0,w4,w1,w22],[w6,w5,w2,w0,w79,w4,w1],[w32,w5,w2,w0,w4,w1,w22],[w5,w20,w0,w3,w4,w1,w22],[w14,w5,w2,w0,w3,w79,w1],[w389,w5,w2,w0,w3,w4,w1],[w13,w5,w70,w0,w3,w4,w1],[w27,w5,w34,w0,w3,w4,w1],[w5,w2,w390,w0,w3,w4,w1],[w391,w5,w2,w0,w3,w4,w1],[w5,w2,w12,w34,w3,w4,w1],[w10,w5,w2,w34,w3,w4,w1],[w6,w5,w2,w34,w0,w4,w1],[w13,w5,w20,w0,w3,w4,w1],[w392,w5,w2,w0,w3,w4,w1],[w5,w2,w12,w0,w3,w66,w1],[w6,w5,w2,w0,w66,w4,w1],[w14,w5,w2,w0,w3,w66,w1],[w13,w94,w5,w0,w3,w4,w1],[w13,w5,w16,w0,w3,w4,w1],[w13,w5,w16,w0,w3,w1],[w5,w2,w393,w0,w3,w4,w1],[w394,w5,w2,w0,w3,w4,w1],[w13,w33,w5,w2,w0,w4,w1],[w13,w6,w5,w97,w0,w4,w1],[w13,w6,w5,w76,w0,w4,w1],[w13,w32,w5,w2,w0,w4,w1],[w138,w31,w2,w0,w3,w4,w1],[w5,w145,w2,w0,w3,w4,w1],[w211,w5,w2,w0,w3,w4,w1],[w5,w31,w2,w12,w3,w4,w1],[w6,w5,w31,w2,w0,w4,w1],[w138,w31,w2,w3,w4,w1],[w5,w145,w31,w2,w3,w4,w1],[w211,w5,w31,w2,w3,w4,w1],[w6,w5,w31,w2,w4,w1],[w14,w5,w31,w2,w3,w4,w1],[w5,w182,w47,w2,w0,w4,w1],[w395,w5,w47,w2,w0,w4,w1],[w5,w396,w47,w2,w0,w4,w1],[w397,w5,w47,w2,w0,w4,w1],[w5,w47,w2,w12,w0,w4,w1],[w10,w5,w47,w2,w0,w4,w1],[w14,w5,w47,w2,w0,w4,w1],[w108,w16,w2,w0,w3,w4,w1],[w212,w5,w2,w0,w3,w4,w1],[w5,w16,w2,w12,w0,w3,w1],[w6,w5,w16,w2,w0,w4,w1],[w108,w16,w2,w0,w3,w1],[w5,w145,w16,w2,w0,w3,w1],[w212,w5,w16,w2,w0,w3,w1],[w10,w5,w16,w2,w0,w3,w1],[w6,w5,w16,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_6 : LevelN true s20_T 6 s20_d_6_6 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 177 [7714091876767285023,4945198110460625631,4818643033937469237,3759929831704505841,17596865063626752735,1005053743218334477,13061247322160346299,7218693246283871155,4818715459145122527,3838281955659437561,1005564143950114290,16086512068353607115,17072233551898197058,16123445354597053823,6340578854183160576,13904160079456628972,873501498483682801,1005339578615153375,16975208287301468651,12736425217859978847,18209161962427643060,17712487716833386242,12967200126113131217,13897909697050966847,13023600106307187889,4559100762961227252,12970309556044238795,3311165488528289851,18239373079501404757,1936879825166606170,1]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_7 : List (List Nat) := [[w5,w2,w0,w398,w3,w4,w1],[w46,w27,w5,w0,w3,w4,w1],[w45,w6,w27,w5,w0,w4,w1],[w27,w5,w20,w0,w3,w4,w1],[w37,w48,w2,w0,w3,w4,w1],[w37,w2,w0,w110,w3,w4,w1],[w46,w37,w2,w0,w3,w4,w1],[w146,w37,w2,w0,w3,w4,w1],[w37,w2,w122,w0,w3,w4,w1],[w37,w2,w0,w3,w4,w1,w58],[w41,w37,w2,w0,w3,w4,w1],[w98,w37,w2,w0,w3,w4,w1],[w10,w37,w2,w12,w3,w4,w1],[w6,w37,w2,w12,w0,w4,w1],[w37,w2,w12,w0,w3,w21,w1],[w5,w48,w0,w110,w3,w4,w1],[w46,w146,w5,w0,w3,w4,w1],[w46,w399,w2,w0,w3,w4,w1],[w5,w2,w0,w3,w4,w1,w400],[w10,w46,w5,w2,w3,w4,w1],[w6,w46,w5,w2,w0,w4,w1],[w139,w5,w2,w12,w0,w4,w1],[w5,w2,w122,w0,w3,w4,w58],[w401,w5,w2,w0,w3,w4,w1],[w139,w5,w2,w0,w4,w1],[w41,w5,w2,w0,w3,w4,w58],[w10,w5,w2,w12,w3,w4,w58],[w5,w2,w12,w0,w3,w21,w58],[w402,w2,w0,w3,w4,w1,w58],[w5,w403,w2,w0,w3,w4,w1],[w6,w5,w2,w0,w4,w1,w58],[w5,w2,w0,w3,w21,w1,w58],[w5,w77,w12,w0,w3,w4,w1],[w5,w63,w12,w0,w3,w4,w1],[w41,w98,w5,w2,w0,w3,w4],[w41,w5,w77,w0,w3,w4,w1],[w41,w5,w63,w0,w3,w4,w1],[w5,w63,w2,w0,w3,w4,w1],[w5,w63,w0,w3,w4,w1],[w41,w5,w2,w53,w3,w4,w1],[w41,w5,w2,w0,w3,w88,w1],[w41,w6,w5,w2,w0,w4,w1],[w41,w5,w2,w0,w3,w21,w1],[w5,w2,w140,w12,w0,w4,w1],[w10,w98,w5,w2,w12,w3,w4],[w98,w5,w2,w12,w0,w3,w21],[w5,w404,w2,w0,w3,w4,w1],[w5,w2,w140,w0,w4,w1],[w10,w5,w2,w12,w3,w88,w1],[w10,w6,w5,w2,w12,w4,w1],[w10,w5,w2,w12,w3,w21,w1],[w405,w6,w5,w2,w0,w4,w1],[w6,w5,w2,w406,w0,w4,w1],[w407,w6,w5,w2,w0,w4,w1],[w6,w5,w2,w408,w0,w4,w1],[w62,w6,w5,w2,w12,w4,w1],[w6,w5,w2,w12,w0,w111,w1],[w6,w5,w2,w12,w0,w21,w1],[w89,w5,w2,w12,w0,w3,w1],[w68,w5,w2,w12,w3,w21,w1],[w32,w5,w2,w12,w0,w21,w1],[w33,w5,w2,w0,w213,w4,w1],[w10,w60,w5,w2,w3,w4,w1],[w60,w33,w5,w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_7 : LevelN true s20_T 6 s20_d_6_7 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 134 [16124063136704311877,1005359206450983506,2255192875519369083,17343734758214217204,12753754318424956838,1004779590358342443,6272945898930515904,4615617128429844511,16080994745458409695,6484656658381142354,13898026184065620779,8133334157192458682,14208279241977630200,13686997548354261727,14703680293745047052,16356545952036508383,13673173970417831471,18325955665538627685,2293790159845434669,16136959449560784655,1598208613123223650,940689101042298354,9205602954227204319,11701160337831157527,13156803679194669791,1005939750480174981,3974908162734261]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_8 : List (List Nat) := [[w5,w2,w0,w409,w3,w4,w1],[w6,w60,w5,w2,w0,w4,w1],[w10,w87,w5,w2,w3,w4,w1],[w62,w33,w5,w2,w28,w4,w1],[w33,w87,w5,w2,w0,w4,w1],[w410,w33,w5,w2,w0,w4,w1],[w33,w5,w2,w411,w0,w4,w1],[w412,w33,w5,w2,w0,w4,w1],[w33,w5,w413,w2,w0,w4,w1],[w414,w33,w5,w2,w0,w4,w1],[w33,w5,w2,w0,w415,w4,w1],[w14,w33,w5,w2,w0,w4,w1],[w5,w416,w2,w0,w3,w4,w1],[w6,w87,w5,w2,w0,w4,w1],[w62,w6,w5,w2,w28,w4,w1],[w5,w25,w28,w0,w3,w4,w1],[w5,w20,w28,w0,w3,w4,w1],[w38,w5,w121,w0,w3,w4,w1],[w10,w5,w119,w2,w0,w3,w1],[w143,w5,w70,w0,w3,w4,w1],[w417,w5,w2,w0,w3,w4,w1],[w6,w5,w70,w2,w0,w4,w1],[w10,w5,w77,w0,w3,w4,w1],[w10,w5,w63,w0,w3,w4,w1],[w10,w5,w2,w53,w3,w4,w1],[w418,w5,w2,w0,w3,w4,w1],[w6,w5,w2,w0,w88,w4,w1],[w14,w5,w2,w0,w3,w88,w1],[w10,w6,w5,w2,w106,w4,w1],[w10,w32,w5,w2,w0,w4,w1],[w10,w5,w25,w0,w3,w4,w1],[w10,w5,w20,w0,w3,w4,w1],[w45,w6,w5,w76,w0,w4,w1],[w6,w5,w2,w419,w0,w4,w1],[w6,w5,w2,w0,w420,w4,w1],[w45,w6,w5,w2,w0,w4,w135],[w45,w6,w5,w97,w0,w4,w1],[w6,w5,w95,w2,w0,w4,w1],[w6,w5,w95,w2,w4,w1],[w6,w5,w65,w2,w0,w4,w1],[w6,w5,w65,w2,w0,w1],[w6,w5,w2,w421,w0,w4,w1],[w6,w5,w2,w0,w197,w4,w1],[w86,w6,w5,w76,w0,w4,w1],[w6,w183,w5,w2,w0,w4,w1],[w6,w422,w5,w2,w0,w4,w1],[w6,w5,w423,w2,w0,w4,w1],[w62,w6,w5,w2,w106,w4,w1],[w6,w5,w2,w0,w424,w4,w1],[w62,w6,w5,w2,w0,w4,w184],[w6,w425,w5,w2,w0,w4,w1],[w6,w426,w5,w2,w0,w4,w1],[w67,w6,w5,w104,w0,w4,w1],[w6,w5,w104,w0,w4,w1],[w67,w6,w5,w96,w0,w4,w1],[w6,w5,w96,w2,w0,w4,w1],[w6,w5,w96,w0,w4,w1],[w6,w5,w2,w427,w0,w4,w1],[w67,w6,w5,w2,w0,w111,w1],[w67,w6,w5,w2,w0,w4,w141],[w67,w6,w5,w2,w0,w21,w1],[w6,w428,w5,w2,w0,w4,w1],[w6,w185,w5,w2,w0,w4,w1],[w6,w14,w5,w2,w0,w111,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_8 : LevelN true s20_T 6 s20_d_6_8 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 124 [15050903570893529823,17753998681040614361,3312224761321414626,16122057597930828422,3310664020747484368,7124595851911159686,1359957473686334971,16112223598456221183,12103845618171136673,11172856390588588767,15433263468517241055,13255883597383188703,2303078820065901599,15130070984006008060,1117168574108098474,2236914612904078840,4818757052647169965,8867021842461765115,16122057595915710943,17388271777413561296,17847671117274093357,3313147487105005069,5725779337989135655,18433479010590594289,8646082194581690157,34250947081261279]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_9 : List (List Nat) := [[w6,w89,w5,w2,w0,w4,w1],[w6,w68,w5,w2,w0,w4,w1],[w6,w14,w5,w25,w0,w4,w1],[w6,w5,w25,w0,w4,w1],[w6,w14,w5,w20,w0,w4,w1],[w6,w5,w20,w2,w0,w4,w1],[w6,w5,w20,w0,w4,w1],[w6,w5,w2,w53,w0,w4,w1],[w32,w5,w2,w0,w4,w214,w1],[w89,w32,w5,w2,w0,w4,w1],[w14,w89,w5,w2,w0,w3,w1],[w5,w2,w208,w0,w3,w4,w1],[w68,w32,w5,w2,w0,w4,w1],[w5,w429,w2,w0,w3,w4,w1],[w67,w32,w5,w2,w0,w21,w1],[w430,w32,w5,w2,w0,w4,w1],[w32,w5,w2,w431,w0,w4,w1],[w432,w32,w5,w2,w0,w4,w1],[w32,w5,w433,w2,w0,w4,w1],[w186,w32,w5,w2,w0,w4,w1],[w32,w5,w2,w434,w0,w4,w1],[w14,w5,w25,w0,w3,w21,w1],[w14,w5,w20,w0,w3,w21,w1],[w5,w2,w53,w0,w3,w21,w1],[w59,w5,w25,w0,w3,w4,w1],[w5,w20,w25,w0,w3,w4,w1],[w41,w5,w25,w0,w3,w4,w1],[w5,w25,w53,w0,w3,w4,w1],[w14,w435,w25,w0,w3,w4,w1],[w14,w5,w16,w25,w0,w3,w1],[w215,w5,w20,w0,w3,w4,w1],[w41,w5,w20,w0,w3,w4,w1],[w5,w20,w53,w0,w3,w4,w1],[w14,w5,w69,w20,w0,w3,w1],[w120,w5,w2,w0,w3,w4,w1],[w5,w210,w20,w0,w3,w4,w1],[w120,w5,w20,w0,w3,w4,w1],[w14,w5,w77,w0,w3,w4,w1],[w14,w5,w63,w0,w3,w4,w1],[w436,w5,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_9 : LevelN true s20_T 6 s20_d_6_9 := levelStep_fast (nl := 265) (nx := s20_x_5) (decHints s20_P 55 [6893412292873222239,15756412776256769529,5693947824346493393,1141648705270386160,16072570874756992505,769998381918581874,13897958014380597003,17902616943218591940,18176377660449442829,18136523404779427629,47256226589]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := (((s20_d_6_0 ++ s20_d_6_1) ++ (s20_d_6_2 ++ (s20_d_6_3 ++ s20_d_6_4))) ++ ((s20_d_6_5 ++ s20_d_6_6) ++ (s20_d_6_7 ++ (s20_d_6_8 ++ s20_d_6_9))))
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append (LevelN_append (LevelN_append s20_l_6_0 s20_l_6_1) (LevelN_append s20_l_6_2 (LevelN_append s20_l_6_3 s20_l_6_4))) (LevelN_append (LevelN_append s20_l_6_5 s20_l_6_6) (LevelN_append s20_l_6_7 (LevelN_append s20_l_6_8 s20_l_6_9))))
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 616 = s20_d_6.length := by decide +kernel
def s20_d_7_0 : List (List Nat) := [[w17,w2,w0,w3,w4,w1],[w8,w7,w2,w0,w3,w4,w1],[w23,w8,w2,w0,w3,w4,w1],[w8,w18,w2,w0,w3,w4,w1],[w8,w2,w0,w3,w4,w1,w22],[w13,w8,w2,w0,w3,w4,w1],[w27,w8,w2,w0,w3,w4,w1],[w10,w8,w2,w3,w4,w1],[w6,w8,w2,w0,w4,w1],[w8,w2,w0,w3,w21,w4,w1],[w14,w8,w2,w0,w3,w4,w1],[w15,w2,w0,w3,w4,w1],[w9,w11,w2,w0,w3,w4,w1],[w19,w9,w2,w0,w3,w4,w1],[w9,w7,w2,w0,w3,w1],[w9,w18,w2,w0,w3,w4,w1],[w9,w2,w0,w3,w4,w1,w22],[w13,w9,w2,w0,w3,w4,w1],[w27,w9,w2,w0,w3,w4,w1],[w9,w2,w28,w0,w3,w4,w1],[w10,w9,w2,w0,w3,w4,w1],[w6,w9,w2,w0,w4,w1],[w5,w48,w11,w2,w0,w3,w4,w1],[w5,w48,w2,w0,w3,w4,w1],[w81,w5,w11,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_0 : LevelN true s20_T 7 s20_d_7_0 := levelStep_fast (nl := 616) (nx := s20_x_6) (decHints s20_P 1002 [1215877273739524511,8022408371662363471,15123122501080556796,1440113619439301096,12690892230424261183,1946105065924325857,13320890265466968973,7871258354778436065,2502627120255810669,17307082108847926459,3183125449885691862,13487386964637978139,17492459031149353915,6321102103401929506,7384514646126828315,11492018532027709087,10452276055798416126,8892903986231463707,1110689466911955835,5717389451299066097,18180861244712832854,12332529385346911379,10511232659579048415,1941528284635003314,11743621714993090427,13382368502132226607,8788690421041068730,11481844872367799677,17849946133640233719,5039544479831260064,2240529953182392335,5484112327818509158,13387301011563279739,1365469635808899624,5725473532096224027,3446083019250910407,10030066673500525558,8889703102277836683,8887145212076226639,2160258539177421949,3098115587708779274,4248723464965028731,3744830642967256187,16697992250812771500,18353962526635149296,17833986573269257290,4475621583215517530,2483163583773057503,922127469547020482,17879151979228175372,2046311395253845875,2159510827500666718,12817165314088771562,2199919935992045040,13143362961590581423,16554474865804337637,9509948343559593601,16738470867542471519,2276000200004245493,16091960562259316986,13582710253747810848,15563810138179354839,6979031155900951215,7832287221728204301,3322431636281039629,1366272938261723743,18207908136951987119,6849399791699263450,14775777827058933606,4604070524389891021,11664126554615443894,1016588631367683582,2158844761192922799,17586041161319273836,12808127517672045597,17374639547583559666,3166750825294929672,10317231152441766799,2278042913895211700,13502037266417013217,5836523467810140850,10308161980027024655,15275562588787760998,12745950907929588927,18283973273737452532,13775151778657386328,13285864473006902775,16097636567399213908,13833733363883555312,17488241029599196345,18425546463220674450,17491898182512933752,7871244137370984205,3701461952961431252,16342823355374615539,10361646817671519729,5422603025986313209,18329452450842593167,1142772886733352949,3176992543410727156,14538058432834266357,17001848069157562105,16112523897582558107,10349540983455134705,12817453719899310325,11513727001855783924,8788064343162693879,17578876210516028491,5416700005355309899,7358712600398798635,5491791665128491884,17997069481711826251,2262550827898710965,13795924051512997555,13164144220282602690,8012465103465817846,9581495124354878293,5408307804907588437,13021708536036261775,17560857879642844414,1096891389823437628,13024056855771455738,6228456195383144931,17488250725818392799,18307098351263020557,15986640347671251923,15334587835161424031,4407664889370074355,14226013409188449835,11492329406217539776,13597278434196832944,14754551801469518514,17491062562252094460,17430541132475804425,16118433618172284973,16118940655390948354,4320893464068660738,12824879049786898022,3962199133630995551,18095301614056699247,206975312026345356,13527482069013085151,18424682729236847579,15791025404450955021,16122247936421735921,18298371151337602544,17622831559724770220,30381431588]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_1 : List (List Nat) := [[w81,w5,w2,w0,w3,w4,w1],[w5,w105,w11,w2,w0,w3,w4,w1],[w5,w105,w2,w0,w3,w4,w1],[w5,w11,w2,w0,w3,w4,w1,w36],[w5,w2,w0,w3,w4,w1,w36],[w38,w5,w11,w2,w0,w3,w4,w1],[w38,w5,w2,w0,w3,w4,w1],[w73,w5,w11,w2,w0,w3,w4,w1],[w73,w5,w2,w0,w3,w4,w1],[w5,w11,w7,w2,w0,w3,w4,w1],[w5,w11,w7,w0,w3,w4,w1],[w23,w5,w11,w0,w3,w4,w1],[w5,w11,w18,w2,w0,w3,w4,w1],[w5,w11,w18,w0,w3,w4,w1],[w13,w5,w11,w2,w0,w3,w4,w1],[w27,w5,w11,w0,w3,w4,w1],[w10,w5,w11,w2,w3,w4,w1],[w6,w5,w11,w2,w0,w4,w1],[w5,w11,w2,w0,w3,w21,w4,w1],[w14,w5,w11,w2,w0,w3,w4,w1],[w5,w2,w107,w0,w3,w4,w1],[w5,w2,w0,w3,w4,w1,w80],[w5,w2,w209,w0,w3,w4,w1],[w19,w5,w7,w0,w3,w4,w1],[w19,w5,w18,w0,w3,w4,w1],[w19,w5,w2,w12,w3,w4,w1],[w6,w19,w5,w2,w0,w4,w1],[w19,w5,w2,w0,w3,w21,w4,w1],[w14,w19,w5,w2,w0,w3,w4,w1],[w5,w48,w7,w2,w0,w3,w4,w1],[w75,w5,w7,w2,w0,w3,w4,w1],[w75,w5,w2,w0,w3,w4,w1],[w5,w69,w7,w2,w0,w3,w4,w1],[w5,w69,w2,w0,w3,w4,w1],[w5,w7,w2,w0,w3,w4,w1,w57],[w5,w2,w0,w3,w4,w1,w57],[w59,w5,w7,w2,w0,w3,w4,w1],[w59,w5,w2,w0,w3,w4,w1],[w52,w5,w7,w2,w0,w3,w4,w1],[w52,w5,w2,w0,w3,w4,w1],[w5,w7,w18,w2,w0,w3,w4,w1],[w5,w7,w0,w3,w4,w1,w22],[w13,w5,w7,w2,w0,w3,w4,w1],[w13,w5,w7,w0,w3,w4,w1],[w5,w7,w2,w12,w0,w3,w1],[w5,w7,w2,w28,w0,w3,w4,w1],[w10,w5,w7,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_1 : LevelN true s20_T 7 s20_d_7_1 := levelStep_fast (nl := 616) (nx := s20_x_6) (decHints s20_P 1164 [17356593825961890885,16077202301433804671,12758434899072776210,18370429015745756605,16130663709106298640,16073626006989111280,17922272216881167122,17378825894112383277,135059587672069201,2157637024150031121,1234794658259984160,17378812488633556465,3387328075811200207,5981307297367785715,8227511161154565204,1092724203296662239,67571183640387616,3436859978264027168,17564652036433588979,3313155969788383533,14939642701631246290,17834132339211172542,14921320512984447245,4620125180533604604,5993727257669153503,1005727010435076319,8299569858159316918,11498584827249176049,2378463713482260818,3310883599201402898,12442339331785568675,14064162537750319583,11462398938869056159,1359860806499168530,16121684900029062954,3664764120936068609,13187066856549122610,3311591444072756029,3310160238260435747,13527529179875303395,15812171209449126875,4818811006026711519,3310386528424943362,16069085204386484020,5331645354244700417,4912847815542637023,17477099424373604831,3314329448913924653,11537647817802317924,13617705497983396530,18388058937530190603,16122032632663026598,17296429373249681474,16122035931206888380,15145027938474834754,2306106895278930287,955572104633507874,49572541516000427,16085516228792979679,14613214179758045730,17594997018368159226,5961487621313247,3171061628874674911,17450606190499250370,10605400218609573788,11830380364218772977,17533322315536679647,16097322974786307373,3312770120873277266,17908101460837456037,12462057927600037771,7146644310896910233,17672933165518981249,1392421041206178861,16370006049743917791,3451215262107492128,445285797641661940,12994101272034815472,13815284420721900475,2161642255457333823,7124430728009316097,80501549959622130,16139570852727480315,5841696121381500258,8515726792075510868,3310710885666648544,17442968197662673798,8219596475946997293,4972030488361984735,2319668227882068805,17399500044840796192,7124469328239345949,12751676194662584332,7362808160116137741,13227067025143872432,16068891517555441599,8277611424837926498,1288024344265473968,16069532726727224821,17297043167252251506,1287898628906579501,3311397930025218600,12350891011993690086,3745625410356318687,13633517097672498131,1287896650019791583,13661438507424399290,7434879758622711803,16115900339338551997,15505326662415793010,7327953774548541354,5056972400414459318,1007785454790389233,8277512154878872223,1222496334992564135,16078408615476486879,15250164048396418,2823182346431398623,11509970491541498815,11517378804248358385,4923422715478408113,8868115273395413557,5201078136123497975,16139770473328509663,16118697525606334210,16140174748450420354,1838276838542931842,795959685674911045,8606689512273352369,1228105572304362993,18307660139944882911,13583664690395603229,7934764067365920240,16730294101537817311,1287984345797287728,16071427272658568911,3310753953350693266,1005308631430591064,218080193096316858,5273135385347487411,4924003257701760191,17448122580822732277,14559565285005687085,3417343909191783135,18203795346281340401,16121532532531239213,13370909912561867410,10583398848574709523,3679442224070017373,17955287196157223441,733507442110330641,2440761817878835984,18402517262930260914,17371425761056985629,2440734575403538989,7724205461135561649,3314603906619535539,3611319757299381050,30519032428044767,16099324329165077265,15712486037993227682,3312046618747249375,17515403507114443642,11736126839299459373,17452256779574116353,7776043093880441389,2440901451453751091,483768002576260596,3310648400474726160,16865407478175591338,16085954267822400223,13527496194334641570,4048157909528485939,16874407442777932511,16121687905097720543,3311871819285131378,16096460948673584970,2157702367522190881,7070073840113269602,16090004610511778527,12889299295331685810,17992688940031860535,17303724748053633069,17482123349742263085,11590894637]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_2 : List (List Nat) := [[w6,w5,w7,w2,w0,w4,w1],[w14,w5,w7,w2,w0,w3,w1],[w5,w144,w2,w0,w3,w4,w1],[w5,w2,w0,w3,w4,w1,w116],[w5,w2,w142,w0,w3,w4,w1],[w13,w23,w5,w0,w3,w4,w1],[w23,w5,w2,w28,w0,w3,w4,w1],[w10,w23,w5,w2,w0,w3,w4,w1],[w6,w23,w5,w2,w0,w4,w1],[w13,w5,w18,w2,w0,w3,w4,w1],[w13,w5,w18,w0,w3,w4,w1],[w51,w5,w18,w2,w0,w3,w4,w1],[w51,w5,w2,w0,w3,w4,w1],[w26,w5,w18,w2,w0,w4,w1],[w26,w5,w2,w0,w4,w1],[w61,w5,w18,w2,w0,w3,w4,w1],[w61,w5,w2,w0,w3,w4,w1],[w5,w18,w0,w3,w4,w1,w22],[w5,w18,w2,w12,w0,w3,w4,w1],[w10,w5,w18,w2,w0,w3,w4,w1],[w6,w5,w18,w2,w0,w4,w1],[w14,w5,w18,w2,w0,w3,w4,w1],[w5,w2,w12,w0,w3,w4,w1,w22],[w5,w2,w28,w0,w3,w4,w1,w22],[w10,w5,w2,w0,w3,w4,w1,w22],[w5,w2,w74,w0,w3,w4,w1],[w6,w5,w2,w0,w4,w1,w22],[w5,w2,w0,w3,w21,w4,w1,w22],[w14,w5,w2,w0,w3,w4,w1,w22],[w5,w2,w0,w3,w79,w4,w1],[w38,w13,w5,w2,w0,w3,w4,w1],[w13,w5,w2,w34,w0,w3,w4,w1],[w5,w2,w34,w0,w3,w4,w1],[w59,w13,w5,w2,w0,w3,w4,w1],[w13,w5,w2,w0,w3,w66,w4,w1],[w5,w2,w0,w3,w66,w4,w1],[w13,w27,w5,w0,w3,w4,w1],[w13,w5,w2,w12,w0,w3,w4,w1],[w13,w5,w2,w28,w0,w3,w4,w1],[w13,w10,w5,w2,w0,w3,w4,w1],[w13,w6,w5,w2,w0,w4,w1],[w13,w5,w2,w0,w3,w21,w4,w1],[w13,w14,w5,w2,w0,w3,w4,w1],[w5,w31,w2,w0,w3,w4,w1],[w5,w31,w2,w3,w4,w1],[w5,w47,w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_2 : LevelN true s20_T 7 s20_d_7_2 := levelStep_fast (nl := 616) (nx := s20_x_6) (decHints s20_P 1057 [18280919901193089759,16072271746419387181,3414509364042371522,10002246907404141250,4120215251409448440,1670256306337452767,16121248353443883417,16085798129508127666,16068927230658479042,2159127334860223938,2440779419328044930,17427010808522412857,16105468144576832557,2160781001942235169,1085636153199222658,15826244961719950833,17832884391167341275,8948073958139998749,1130999381107458783,2159971759619423665,13556362480669876146,3310993647223461558,16127986143138280124,13245682404269358274,16858192007786082534,3531669834288734687,49556234050945759,8606693085686140944,807022580559126001,17343639439245644032,3593594454794231625,2158964818931876656,2102600698044312339,1098084393235066352,14042044615050997247,17816130372048822024,12092973609459008557,7394894091435692767,15757019741762972150,10853538700994993951,15195050145224076793,17506668271223397377,13236325024450400991,2806641829111398576,1156249584856674783,4836286636072316705,10039725834605744863,2159322303892138786,2372603101431652163,12328918417522417410,13624197370827685803,17596090486106172922,1711898782687039021,16112517300432378641,1810193968703058673,1360895327818535647,2265860861757500913,8952643626290188711,3312713712646938382,3312150625288118110,12623197330740855166,12762809089402268080,16116447540468980153,1860795481444033442,17406965749728731871,16347910452713545617,7142141467183219482,13165504199046390495,16078656809050616624,1599305046550248418,12733701305712784129,7142134457805581808,16072796799646446047,3311889412998954210,18392563568067154398,72284290751234845,1004602875759747807,16076098387497910363,18434041612685218034,16069907995162763104,1094282399450001906,4818744046494290047,3399649072203898362,3888466169593852639,3310569433662787483,4818589772260937998,1232302878211124731,12905877130141806651,5705485283319708144,3959473025890574080,13326959475881598813,6076093866998439976,3400745466798735604,18315559529694101536,17312364144852070400,12686405897941110573,3310162222822580008,3313170679909703583,17401757053010927055,7358712601120042849,17500725480798986975,1899563146018785931,482695362477159888,17844070071765299935,2157927015663997981,5113488015100298532,2662435520872934508,2159131817798599647,7796889802453677876,13169370693910086111,17439027510705613878,3085774972300242838,10035503808202194895,10343376331088125835,15145027801293983229,15194878158867455883,4908352671602195962,16083269329105313655,16108043387625547011,4746635943739962883,10583336245096627700,7748775157869442737,17545912195351228639,12745023578949659405,3311108012114835130,3027508720299895625,2159287034017678303,17672652064844281684,12898369499155120189,16347800582180847094,7714088934712749566,279097848471400671,7214191004683943423,4464244882371640975,4463700815476154129,3311490771097351008,15050802621881257898,4463190642079705274,6734953421544447776,9670036614863545119,4465769361608556024,14200939521334696640,2258259581553472965,13954985992755228147,3473237803028299798,14568574164635812831,14899293249510391285,17054266115310099962,8629160777425538959,1807033287810350095,12448225124385947938,13955681137961079775,14633285634027236858,17204278474957733374,16149572642639977714,9947885413720834289,3313173649035927775,17009834023173619973,4465495910477020656,12875768373789503746,2215402813065589486,16114999040457699808,1007294347151798819,106634679563837354,18059680401041121182,1004608535212061091,388226986]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_3 : List (List Nat) := [[w5,w16,w2,w0,w3,w4,w1],[w5,w16,w2,w0,w3,w1],[w27,w5,w2,w12,w0,w3,w4,w1],[w10,w27,w5,w2,w0,w3,w4,w1],[w6,w27,w5,w2,w0,w4,w1],[w14,w27,w5,w2,w0,w3,w4,w1],[w37,w2,w12,w0,w3,w4,w1],[w5,w48,w2,w12,w0,w3,w4,w1],[w5,w2,w12,w0,w110,w3,w4,w1],[w46,w5,w2,w12,w0,w3,w4,w1],[w46,w5,w2,w0,w3,w4,w1],[w146,w5,w2,w12,w0,w3,w4,w1],[w5,w2,w122,w12,w0,w3,w4,w1],[w5,w2,w122,w0,w3,w4,w1],[w5,w2,w12,w0,w3,w4,w1,w58],[w5,w2,w0,w3,w4,w1,w58],[w41,w5,w2,w12,w0,w3,w4,w1],[w41,w5,w2,w0,w3,w4,w1],[w98,w5,w2,w12,w0,w3,w4,w1],[w98,w5,w2,w0,w3,w4,w1],[w10,w5,w2,w12,w3,w4,w1],[w6,w5,w2,w12,w0,w4,w1],[w5,w2,w12,w0,w3,w21,w1],[w5,w2,w28,w0,w213,w3,w4,w1],[w60,w5,w2,w28,w0,w3,w4,w1],[w60,w5,w2,w0,w3,w4,w1],[w10,w5,w2,w28,w3,w4,w1],[w33,w5,w2,w28,w0,w4,w1],[w33,w5,w2,w0,w4,w1],[w87,w5,w2,w28,w0,w3,w4,w1],[w87,w5,w2,w0,w3,w4,w1],[w6,w5,w2,w28,w0,w4,w1],[w14,w5,w2,w28,w0,w3,w4,w1],[w38,w10,w5,w2,w0,w3,w4,w1],[w10,w5,w2,w121,w0,w3,w4,w1],[w143,w10,w5,w2,w0,w3,w4,w1],[w10,w5,w70,w2,w0,w3,w4,w1],[w5,w70,w2,w0,w3,w4,w1],[w41,w10,w5,w2,w0,w3,w4,w1],[w10,w5,w2,w0,w3,w88,w4,w1],[w5,w2,w0,w3,w88,w4,w1],[w10,w6,w5,w2,w0,w4,w1],[w10,w5,w2,w0,w3,w21,w4,w1],[w10,w14,w5,w2,w0,w3,w4,w1],[w45,w6,w5,w2,w0,w4,w1],[w6,w5,w2,w97,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_3 : LevelN true s20_T 7 s20_d_7_3 := levelStep_fast (nl := 616) (nx := s20_x_6) (decHints s20_P 1135 [7490889454673083893,13818085666560146684,2887897199195209667,36300892048342514,4469839175501157169,11690780599814994747,1097536359283768123,14042007150916501752,2162272956168797203,143266459316105212,17811581482827725614,14042007111258333757,16177196908961198099,8282434728842313205,3737722162704753631,17299238697160609552,4464773265787879741,17339131586284483410,374607645559825213,2584834211402878156,16442068706546023606,1232537361657086332,1765716517840426598,1842287892789018097,5400115243176312305,6893590658028040171,18218243425502863632,2584820926900030969,5738744757707005751,3140403331257570553,5998214295124767007,13273198212844762079,17357362946095132146,4465657538841091652,12992818120962072483,5752009261671571890,4463558935221321204,4463366276600946515,17780456946193100548,3313470667498917780,670808690326319082,17829723399184658994,17724529832867337277,13217877045502297318,4746569401701314365,4463387406646507388,3451725917424181044,5977736551945163509,2246728383829716925,5977736599766709215,13061529377713701855,955290350752873917,13709484564184908767,4464428717629832380,2152120072784859508,1690839748954045936,17374273372090745311,11503105982320145437,4890755529767359733,3658116911943900954,4464573515740870783,17344170605075056084,9151899241508233044,4464141312440109048,5725149209457385460,9795985552053714421,16115073522221396530,4466952703578075475,6043729810886352819,1218118273025107,17821833776359363551,1006401482198451517,11503387503861423949,14635341977591534805,18210480625330475231,4464772789516717872,17405302036733309637,1577735402706384189,1438123757038539844,1521637744421581090,6128819728390579167,17924571867444199647,6128819724611425565,3732285336275775969,3732135118959140627,924150452799497183,16113031454234107660,4463386961699009603,4464001674365886388,16088614874378395430,4465147366705329507,13118810863792265350,7228107760853007861,17916801320485886344,17404312027427481389,17908995039873201213,18389287557677393469,3313368253213725981,16097305373616365512,14140725079312180817,2161257090741457887,18285395406630345829,16129147243618842173,16107969813564749393,17743603161794213713,1248698894095241695,2159326839385563787,150657227327463301,10055294549004246816,16108121964789498591,13281642041226163890,4465409052888660152,3049464322971673127,4463547845896506386,13551650374392287734,4412702020850671473,16133650821426247809,6286446611895750771,17758783076618541073,14454089666374104893,16132736295817310443,9359554780168199027,4412702880135331134,18316107763024862849,1374688048602762541,14356910665238057448,5899494776244395825,12889113314178055677,16131087699195850757,2536109147191475537,18292585808413936973,15356709411559032093,2158196049361849677,17430370854242607061,13119474513817363741,2827691104173787237,1734421584746196241,17906057297755627281,4463336739862470432,8646576106342715248,17703593014997451743,12935427884660495661,5205581226771871932,16089177833385533919,12341346379865659809,1783090127664828331,1593701909504437026,153219410427556575,2240010787229772715,16077918809148617215,16102688583298445665,4466647788599244931,18210678786475810709,6079241302507987317,12123110389952855220,8242114859729990160,2160798054661382623,2579319305045008166,2055738046348774194,7511435345248853094,9851692327118298897,10950533474319613432,4465377501984116616,9167252228690941990,18339747492859343386,18195632326200473117,17979459468406028349,7142530494630980125,4984912773350633974,16112114947912359816,10655337898624021395,18122304976192404133,18425034431250226993,16083266807936290093,12590616340196926867,16936663770005943899,12129002649961497311,7583492505681401338,9889335958561067999,6598897721512927]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_4 : List (List Nat) := [[w86,w6,w5,w2,w0,w4,w1],[w6,w5,w76,w2,w0,w4,w1],[w62,w6,w5,w2,w0,w4,w1],[w6,w5,w2,w106,w0,w4,w1],[w67,w6,w5,w2,w0,w4,w1],[w6,w5,w2,w0,w111,w4,w1],[w6,w5,w2,w0,w21,w4,w1],[w6,w14,w5,w2,w0,w4,w1],[w5,w2,w0,w3,w21,w4,w214,w1],[w89,w5,w2,w0,w3,w21,w4,w1],[w89,w5,w2,w0,w3,w4,w1],[w68,w5,w2,w0,w3,w21,w4,w1],[w68,w5,w2,w0,w3,w4,w1],[w32,w5,w2,w0,w21,w4,w1],[w32,w5,w2,w0,w4,w1],[w14,w5,w2,w0,w3,w21,w1],[w59,w14,w5,w2,w0,w3,w4,w1],[w14,w5,w2,w25,w0,w3,w4,w1],[w14,w5,w25,w0,w3,w4,w1],[w5,w25,w0,w3,w4,w1],[w215,w14,w5,w2,w0,w3,w4,w1],[w14,w5,w20,w2,w0,w3,w4,w1],[w14,w5,w20,w0,w3,w4,w1],[w5,w20,w2,w0,w3,w4,w1],[w5,w20,w0,w3,w4,w1],[w41,w14,w5,w2,w0,w3,w4,w1],[w14,w5,w2,w53,w0,w3,w4,w1],[w5,w2,w53,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_4 : LevelN true s20_T 7 s20_d_7_4 := levelStep_fast (nl := 616) (nx := s20_x_6) (decHints s20_P 722 [9992825801996891594,14607775008603848184,17714305267194832325,17735087569057553181,16116934181387897901,11203967053648077203,11223020821942331830,16107252907547661279,2203350494882954643,1512772829449154935,14448976831462633807,10655422457482167905,17984109024580877823,16093083246423644733,14038512390715770209,16076953665667575681,10336851346629560914,6610365647532842888,3311234254969005494,3245474626402122357,1689212965281555423,16094570236947742200,18044303002478443442,16112258754981886525,11215053419359798371,10836187808112878559,10012081555933224857,4465631489301016799,10446549835845310938,11053441362637289743,7196662748417012447,16112018953733398407,16072007835251219363,18003770593075205985,1843761569851634064,17378051722787372538,10921529886239204925,7327936177836908439,16114921664590771638,16099029418460030131,1780012055722325939,3312843862683548049,16106594034261760300,4465708116205812147,3310450584434499499,8617107908206731973,17510055494561653215,4463368388367998919,10817073156085214134,9940213202366346207,13122922395101943795,55501101849228255,16102539232402125791,2158106290523257697,18211639684745911494,7052375108481766701,18103897764099997179,1211698156666745113,17373396285498716569,10492652516770308065,17348955509722519825,16085800081938127933,16815383270360478915,2158034361754652433,17369553717004471755,10413131450158146861,16795633712836243742,17408965523747512081,14114151454438550589,3693863609950412280,16265662588335815263,4464981497095062321,4463239020667920284,4272840710574508972,4463262836674773727,18176462107180993452,4281865454862978109,8141293651230973710,16091910944227015483,17573061394381534131,4484281693396655984,14120226295812056847,17330941111996511519,2242295377468579779,12818288110437528037,18175948013493416886,18175959390310968816,17560072336475086641,4752457648516934717,827604540614366175,3260026347091439374,827604557023354123,13316492218941654286,2333673209350451376,12912134004076789234,4752457686903173888,3310955730673238751,16077080178232385535,819247110068684467,2252350479480556606,16090810742610935284,16191600770824655923,2236386808669158897,2124359758320361652,17857862607737855499,15267128236103944253,14717192521335567568,4464430985368425439,17641959099159666572,18293022872900072989,7795151019468391981,8576856986611867613,16078751019983466975,10970193501091057777,15619573721783628255,13]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7 : List (List Nat) := ((s20_d_7_0 ++ s20_d_7_1) ++ (s20_d_7_2 ++ (s20_d_7_3 ++ s20_d_7_4)))
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := (LevelN_append (LevelN_append s20_l_7_0 s20_l_7_1) (LevelN_append s20_l_7_2 (LevelN_append s20_l_7_3 s20_l_7_4)))
def s20_x_7 := toC16 s20_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_7 : 192 = s20_d_7.length := by decide +kernel
def s20_d_8_0 : List (List Nat) := [[w8,w2,w0,w3,w4,w1],[w9,w2,w0,w3,w4,w1],[w5,w11,w2,w0,w3,w4,w1],[w19,w5,w2,w0,w3,w4,w1],[w5,w7,w2,w0,w3,w4,w1],[w23,w5,w2,w0,w3,w4,w1],[w5,w18,w2,w0,w3,w4,w1],[w5,w2,w0,w3,w4,w1,w22],[w13,w5,w2,w0,w3,w4,w1],[w27,w5,w2,w0,w3,w4,w1],[w5,w2,w12,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8_0 : LevelN true s20_T 8 s20_d_8_0 := levelStep_fast (nl := 192) (nx := s20_x_7) (decHints s20_P 840 [6457931319963042277,17415907319943914014,16625594719962570499,17777103998078115363,7079498436394818500,17488237386706207774,18324898657464346179,4548127537921617666,3950490192082825909,1104806072873717534,5833254779627048773,15132625117654499118,3455667047158870254,16860807831586815410,17464840574391809583,1067421429883935005,17793962928019009773,15138832855602688127,15240004036624096814,289652823683713022,17325470912335455492,65616587011391521,16143748730908646896,17599947436365659681,193423898916839058,16301608854201204526,13019662389797069301,15379026185027287039,16635012164393921862,3595793228474051893,16081143411271642931,9211848045184809121,17825152895763611133,2160461089756315543,13475244021608734475,16428304406006278896,697929263663722243,17429922264731466749,15124210406647643029,264289489673253359,2314850428401222661,17361500189864173040,6845485391693218563,17431234051832749578,17793755675527159536,16153901904209965792,2157755418518010609,1089362103769305083,11263817399228101103,11501239074832865732,14537934731333790154,12349698440865677081,8941265800012886546,17854170938366588686,861052893702224925,12697319152693133791,17852405295754936074,16713349698884251754,17868796552839958191,16699638766082132907,2950052444900326417,213612966295969281,17789289241534029437,17430571991814103162,68555653643243307,2305878451015447695,31627477159730781,2157343750295437168,14216743347187363949,11307129637303503940,15122850821037225407,6655323847146625272,17852047592154199743,11886341645530038411,12701828687116332620,12725757127688215560,13771460859219652358,7749476668511139273,6799462889107656587,485191854476085391,2471919086695890949,8205662003966967840,3593993577682700039,702572055076274947,16920562628273245982,11597084192045768945,6776460449248451087,13708709521733771323,2210456388366943155,1184230175348419281,1099739629324788495,3527411710807969619,2520484301300294430,212196861940793711,4062020253079237346,3667050220593577758,1108157504166977778,18199032848287998502,17503518743587942395,2175897175445594720,4579938784328672783,30]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
def s20_d_8_1 : List (List Nat) := [[w5,w2,w28,w0,w3,w4,w1],[w10,w5,w2,w0,w3,w4,w1],[w6,w5,w2,w0,w4,w1],[w5,w2,w0,w3,w21,w4,w1],[w14,w5,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8_1 : LevelN true s20_T 8 s20_d_8_1 := levelStep_fast (nl := 192) (nx := s20_x_7) (decHints s20_P 380 [1576529116601118223,17154021808518676004,2086907231168499473,2214678239879572720,4103336841743030623,8579001127409948303,17368690248621472881,2172370324678761971,13915766754563973820,14706451656588718315,2736164770973240517,206895115330454239,8134295216585715195,13001839545007920941,3387516023672654652,3327209239304129570,2485747218299956940,14626773207565085982,17501803953338773647,17717955753860588118,16630414622195658020,18072836402238795249,10461290269394891053,13038737272014561177,6883813559714902758,18248331692980426742,17900955950827659144,15058130573672183844,5552746333246082862,15059209307088313615,2202529253946050545,18307940682458691057,14264236003333108013,14933687638775599345,17519304013959585581,10444154780049859576,14956728207348300047,1085899196872099580,6787856138222039273,14793432854495966031,2512970089827020277,11686261139295100679,18240387465892012767,17073793957893235245,2375403573927280591,4552801802911691279,15375041519727013073,4228653422116074708,1082829561239080734,5583603596586448082,4175366884108325279,198429323791]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
def s20_d_8 : List (List Nat) := (s20_d_8_0 ++ s20_d_8_1)
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := (LevelN_append s20_l_8_0 s20_l_8_1)
def s20_x_8 := toC16 s20_d_8
theorem s20_n_8 : 16 = s20_d_8.length := rfl
def s20_d_9 : List (List Nat) := [[w5,w2,w0,w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_9 : LevelN true s20_T 9 s20_d_9 := levelStep_fast (nl := 16) (nx := s20_x_8) (decHints s20_P 40 [17718488005495878372,17527006026516079107,16700749638306340772,8229187180337173489,17538573300678494]) s20_cfg s20_l_8 s20_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 10 := lowSearch s20_B s20_l_9 (by decide +kernel)

def T_raw : Nat := 12948974827238117120
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s20_T) (V := 12) (p0 := 8) (p1 := 12) (p2 := 14) (p3 := 30) (by decide +kernel) (by decide +kernel) s20_B (by change LowN true s20_R s20_T 10; exact s20_L) h hlt

end PEqualNP.Outside.L_lib_25184

theorem PEqualNP.Outside.L_lib_25184 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948974827238117120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25184.lower 11 h
  omega
