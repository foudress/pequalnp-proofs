import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133471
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
def w1 : Nat := 18374966859414961920
def w2 : Nat := 14757395258967641292
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18446744069414584320
def w6 : Nat := 17294086455919964160
def w7 : Nat := 13889313184910721216
def w8 : Nat := 18446744073709486080
def w9 : Nat := 18446650250148948650
def w10 : Nat := 14754017507706719424
def w11 : Nat := 17216961135462248174
def w12 : Nat := 4042322160
def w13 : Nat := 14699973487531969536
def w14 : Nat := 18446744072277895850
def w15 : Nat := 18446744073709529770
def w16 : Nat := 4294945450
def w17 : Nat := 5787213827046133840
def w18 : Nat := 18442521884633399280
def w19 : Nat := 18062524867779689130
def w20 : Nat := 16927600444109941482
def w21 : Nat := 9838263505978427528
def w22 : Nat := 4919131752989213764
def w23 : Nat := 18446742978492890880
def w24 : Nat := 18446726485818470400
def w25 : Nat := 18446744073441177600
def w26 : Nat := 18085043209519168250
def w27 : Nat := 18229723555195321596
def w28 : Nat := 18446687779573189836
def w29 : Nat := 4205509290
def w30 : Nat := 18446744072648442048
def w31 : Nat := 4026593280
def w32 : Nat := 1152651755159227050
def w33 : Nat := 1347440720
def w34 : Nat := 17361377598347673840
def w35 : Nat := 11574427654092267680
def w36 : Nat := 13835269164735971328
def w37 : Nat := 18446650248717314730
def w38 : Nat := 922126094231669964
def w39 : Nat := 18216212550151634124
def w40 : Nat := 18446744069414645760
def w41 : Nat := 1152657617789586090
def w42 : Nat := 3435973836
def w43 : Nat := 262705969688302
def w44 : Nat := 3617008641903833650
def w45 : Nat := 9259542123273814144
def w46 : Nat := 17361553176610775200
def w47 : Nat := 18446744073709547520
def w48 : Nat := 17361641481138380960
def w49 : Nat := 4294901760
def w50 : Nat := 275951648832250
def w51 : Nat := 264913582878960
def w52 : Nat := 18374403900871474942
def w53 : Nat := 5497853135693827148
def w54 : Nat := 3746770586177577642
def w55 : Nat := 3746751529407685290
def w56 : Nat := 3526372316402430192
def w57 : Nat := 18446462598732840960
def w58 : Nat := 280366875213566
def w59 : Nat := 18374686483949813760
def w60 : Nat := 17294086456188334080
def w61 : Nat := 18446738211079191210
def w62 : Nat := 61680
def w63 : Nat := 225176545447116
def w64 : Nat := 6124988953138320640
def w65 : Nat := 17215835218375274218
def w66 : Nat := 18446480190918819840
def w67 : Nat := 3941264106
def w68 : Nat := 16909585770718358186
def w69 : Nat := 12297829383820475130
def w70 : Nat := 18422818335611355050
def w71 : Nat := 18432388630850633676
def w72 : Nat := 16204198715729174752
def w73 : Nat := 17361376567555522560
def w74 : Nat := 3472328296227680304
def w75 : Nat := 18446603890271944832
def w76 : Nat := 3038287259199220266
def w77 : Nat := 18062436906849446570
def w78 : Nat := 18446674533894045888
def w79 : Nat := 18446744073709535424
def w80 : Nat := 14757395258967623816
def w81 : Nat := 18446462603027804400
def w82 : Nat := 14757320200119158920
def w83 : Nat := 12297917687000660730
def w84 : Nat := 18446725308997431022
def w85 : Nat := 18446727516610621680
def w86 : Nat := 9151454082924314368
def w87 : Nat := 868294004923223244
def w88 : Nat := 14738254668489084040
def w89 : Nat := 4629771061636907072
def w90 : Nat := 280375465148160
def w91 : Nat := 67555025218437360
def w92 : Nat := 264917625139440
def w93 : Nat := 67555026560635120
def w94 : Nat := 17361588498421825728
def w95 : Nat := 5764695485306654720
def w96 : Nat := 281470681743360
def w97 : Nat := 18446720893771049706
def w98 : Nat := 3689292520605548544
def w99 : Nat := 18379188984066604800
def w100 : Nat := 18446463633819894000
def w101 : Nat := 3612504973555937826
def w102 : Nat := 14703351238792891404
def w103 : Nat := 14757394382794312704
def w104 : Nat := 12249977906276641280
def w105 : Nat := 18374873400926579200
def w106 : Nat := 18446744073620093610
def w107 : Nat := 18446744073709550250
def w108 : Nat := 4294965930
def w109 : Nat := 18446480190918822570
def w110 : Nat := 268372650
def w111 : Nat := 17294086456188336810
def w112 : Nat := 18446462603027806890
def w113 : Nat := 64170
def w114 : Nat := 6148914691236515840
def w115 : Nat := 3472328297305632880
def w116 : Nat := 13527593556008217258
def w117 : Nat := 18446744072635858944
def w118 : Nat := 14450019894223751304
def w119 : Nat := 18446462599001210880
def w120 : Nat := 18446537661876225092
def w121 : Nat := 18446744072850505728
def w122 : Nat := 3689292524041469952
def w123 : Nat := 13889313185719185648
def w124 : Nat := 1145324612
def w125 : Nat := 6148820867675914240
def w126 : Nat := 3458817291183992832
def w127 : Nat := 18446462603027804160
def w128 : Nat := 14757170082422194176
def w129 : Nat := 18413248040372076424
def w130 : Nat := 66992066674950382
def w131 : Nat := 57421771435671756
def w132 : Nat := 18422762114489437320
def w133 : Nat := 18446740762289765628
def w134 : Nat := 18070969245931993800
def w135 : Nat := 71495735022846206
def w136 : Nat := 1022202216686
def w137 : Nat := 17357137812790505696
def w138 : Nat := 17294087486712115440
def w139 : Nat := 18446744009285042160
def w140 : Nat := 1157442765409226768
def w141 : Nat := 18445336677350834170
def w142 : Nat := 13455272147882261178
def w143 : Nat := 4539697694678990592
def w144 : Nat := 4557430618215890688
def w145 : Nat := 12297828652328593920
def w146 : Nat := 18446649520004508160
def w147 : Nat := 6125175870115086080
def w148 : Nat := 13871298511519137920
def w149 : Nat := 281105609588650
def w150 : Nat := 868152717679021132
def w151 : Nat := 9838338564826909900
def w152 : Nat := 18429010879589711808
def w153 : Nat := 211930866303168
def w154 : Nat := 18216198479838769152
def w155 : Nat := 187647121205930
def w156 : Nat := 768438411859724970
def w157 : Nat := 3692707784110842410
def w158 : Nat := 18446744069682954240
def w159 : Nat := 18446725291530972906
def w160 : Nat := 3692707783824253482
def w161 : Nat := 18442521884633377440
def w162 : Nat := 18446744072837188608
def w163 : Nat := 18374966859414940160
def w164 : Nat := 18446744070559908932
def w165 : Nat := 18446744073709503556
def w166 : Nat := 4294919236
def w167 : Nat := 1152654100211371212
def w168 : Nat := 13889313185263048128
def w169 : Nat := 88305875046480
def w170 : Nat := 18446744073355848426
def w171 : Nat := 18446463696812769450
def w172 : Nat := 12297829382473054970
def w173 : Nat := 13450768479534365354
def w174 : Nat := 263886817259520
def w175 : Nat := 264917861072880
def w176 : Nat := 17361553175263355040
def w177 : Nat := 12297917688348080890
def w178 : Nat := 17361377594321142000
def w179 : Nat := 12731870419501494448
def w180 : Nat := 17601461820663854148
def w181 : Nat := 18374966855388368640
def w182 : Nat := 9857404096456984780
def w183 : Nat := 11596945995831746800
def w184 : Nat := 17361641479790960800
def w185 : Nat := 17361553520208158960
def w186 : Nat := 3472328299461538032
def w187 : Nat := 67555029245030640
def w188 : Nat := 17361376567555584240
def w189 : Nat := 1152640029898506240
def w190 : Nat := 14757170958595522764
def w191 : Nat := 16186184042337591456
def w192 : Nat := 17197820544983690922
def w193 : Nat := 17216886076613765802
def w194 : Nat := 6148895926524396612
def w195 : Nat := 18085025548613642986
def w196 : Nat := 17293822573129236480
def w197 : Nat := 12297829383815232170
def w198 : Nat := 17361641477111808240
def w199 : Nat := 12297829383904668330
def w200 : Nat := 3233857728
def w201 : Nat := 4957412933946328268
def w202 : Nat := 14468034567615334600
def w203 : Nat := 18378344610675883788
def w204 : Nat := 13892690936171643084
def w205 : Nat := 47851476196393130
def w206 : Nat := 18446724286795214336
def w207 : Nat := 18441957903887695616
def w208 : Nat := 1230026879504871150
def w209 : Nat := 17361623820232876256
def w210 : Nat := 17361078522594914542
def w211 : Nat := 18302908165848628736
def w212 : Nat := 281466386841598
def w213 : Nat := 264973712421118
def w214 : Nat := 18432332555757604044
def w215 : Nat := 18441940234392235758
def w216 : Nat := 280298155736814
def w217 : Nat := 3689348810446943026
def w218 : Nat := 18445899635894321148
def w219 : Nat := 18446709855705096416
def w220 : Nat := 1157690018086580464
def w221 : Nat := 18441958926089912302
def w222 : Nat := 18446462594437808126
def w223 : Nat := 1229764173535182848
def w224 : Nat := 17361656934430736126
def w225 : Nat := 18369900232523579118
def w226 : Nat := 67253750442421998
def w227 : Nat := 14757448241684217084
def w228 : Nat := 17216978796367773438
def w229 : Nat := 16204214169021509358
def w230 : Nat := 17578380520380888050
def w231 : Nat := 55190329766450
def w232 : Nat := 18446738554676574970
def w233 : Nat := 3689067335470166834
def w234 : Nat := 18446744052234715130
def w235 : Nat := 281449206972410
def w236 : Nat := 12297922102227042046
def w237 : Nat := 17361658016762494970
def w238 : Nat := 1073741824250
def w239 : Nat := 18422724877122972330
def w240 : Nat := 3689348801857008432
def w241 : Nat := 2459583537400132146
def w242 : Nat := 9187061766998130688
def w243 : Nat := 5497853685449641164
def w244 : Nat := 7668058320836127338
def w245 : Nat := 4557573279849627840
def w246 : Nat := 18392419407486713856
def w247 : Nat := 9838387132317104376
def w248 : Nat := 9802234159195260936
def w249 : Nat := 9838262921862875136
def w250 : Nat := 6872316011595390720
def w251 : Nat := 4629912348881109184
def w252 : Nat := 10091594850547567628
def w253 : Nat := 5787390436101386480
def w254 : Nat := 16915778314696714944
def w255 : Nat := 4551519824092217130
def w256 : Nat := 9259612766895915200
def w257 : Nat := 5479838462302243852
def w258 : Nat := 15402545749803718080
def w259 : Nat := 16861734294521965056
def w260 : Nat := 258290743306986
def w261 : Nat := 18446463427661463744
def w262 : Nat := 18374755753182379776
def w263 : Nat := 4557361348983324672
def w264 : Nat := 18446531872260308736
def w265 : Nat := 13835338433968537344
def w266 : Nat := 13889312360277000192
def w267 : Nat := 13889382454143287232
def w268 : Nat := 13835269989369692352
def w269 : Nat := 17361640450346250240
def w270 : Nat := 4919273040233415876
def w271 : Nat := 723543015624968842
def w272 : Nat := 4919132337104766156
def w273 : Nat := 723402415575534250
def w274 : Nat := 868082898690641100
def w275 : Nat := 868293180289502220
def w276 : Nat := 150117696964744
def w277 : Nat := 10127624197330734220
def w278 : Nat := 4919281870686178508
def w279 : Nat := 12297641735351828480
def w280 : Nat := 12252792698994076170
def w281 : Nat := 14699974363705298124
def w282 : Nat := 3074316605982386858
def w283 : Nat := 18446744073422958314
def w284 : Nat := 3692726566002831914
def w285 : Nat := 18446725291817561834
def w286 : Nat := 18368774315436605162
def w287 : Nat := 3614756807729885738
def w288 : Nat := 18368756723250556650
def w289 : Nat := 3614739215543837226
def w290 : Nat := 18442521884633397920
def w291 : Nat := 18442258001842670240
def w292 : Nat := 1148435428713433760
def w293 : Nat := 4611474908973574826
def w294 : Nat := 3526372316402446576
def w295 : Nat := 1152657617700129450
def w296 : Nat := 18446462603027786410
def w297 : Nat := 6148914691236495360
def w298 : Nat := 18446744073172738048
def w299 : Nat := 18446744069414604800
def w300 : Nat := 14699973488353017072
def w301 : Nat := 18446744073709546218
def w302 : Nat := 4294961898
def w303 : Nat := 18446532142843243050
def w304 : Nat := 18226327868150967456
def w305 : Nat := 13889313184910704768
def w306 : Nat := 13889313185971825386
def w307 : Nat := 18216207860047345800
def w308 : Nat := 17294086455919943680
def w309 : Nat := 3472328296227696752
def w310 : Nat := 57421771435689164
def w311 : Nat := 67555025218457840
def w312 : Nat := 18446744072099000320
def w313 : Nat := 18446462603027802858
def w314 : Nat := 60138
def w315 : Nat := 6148914691236511808
def w316 : Nat := 2863311530
def w317 : Nat := 18062469746169399432
def w318 : Nat := 18446744072635871232
def w319 : Nat := 4380943385415662796
def w320 : Nat := 1152657621547806720
def w321 : Nat := 263887085629440
def w322 : Nat := 16141147358858633216
def w323 : Nat := 1220494122279768304
def w324 : Nat := 1075813776603614958
def w325 : Nat := 18446533246649843776
def w326 : Nat := 12682330067674640384
def w327 : Nat := 2964369584
def w328 : Nat := 17361447211177623616
def w329 : Nat := 18446462603027760196
def w330 : Nat := 4919131755953583348
def w331 : Nat := 18446613012782483660
def w332 : Nat := 18446550563957985280
def w333 : Nat := 1342197760
def w334 : Nat := 18446639555680379120
def w335 : Nat := 18446556061516125440
def w336 : Nat := 17361464528485765120
def w337 : Nat := 4294922320
def w338 : Nat := 18446462603027763280
def w339 : Nat := 20560
def w340 : Nat := 1175457438800810064
def w341 : Nat := 18446686903399861248
def w342 : Nat := 1157442766487179344
def w343 : Nat := 5787196166140608576
def w344 : Nat := 18374910784321932288
def w345 : Nat := 4629771061906395216
def w346 : Nat := 22518343081676880
def w347 : Nat := 5787125866115891280
def w348 : Nat := 5787125522518528080
def w349 : Nat := 14757395257822316680
def w350 : Nat := 18446687779573172360
def w351 : Nat := 17293998494989721600
def w352 : Nat := 18374966857988876800
def w353 : Nat := 18446727516610601120
def w354 : Nat := 4042301600
def w355 : Nat := 14757320492176935116
def w356 : Nat := 18446650250148969210
def w357 : Nat := 17361376567555543120
def w358 : Nat := 11529390971955507200
def w359 : Nat := 5832162549594849520
def w360 : Nat := 17678299799219466240
def w361 : Nat := 18446673709260324864
def w362 : Nat := 821047536
def w363 : Nat := 6148891511298015296
def w364 : Nat := 17361587673788104704
def w365 : Nat := 4294951104
def w366 : Nat := 12297829383550986986
def w367 : Nat := 18446462603027792064
def w368 : Nat := 13889313185967701952
def w369 : Nat := 12727366751153598624
def w370 : Nat := 16932104112457837306
def w371 : Nat := 16204128072107073696
def w372 : Nat := 3458817294405267456
def w373 : Nat := 11574427654361755824
def w374 : Nat := 18446744072850558156
def w375 : Nat := 17294033679361818624
def w376 : Nat := 67555026023756016
def w377 : Nat := 12297829382473051886
def w378 : Nat := 12731852758595969184
def w379 : Nat := 16927600444379429626
def w380 : Nat := 13835269165541289984
def w381 : Nat := 3526319539844284656
def w382 : Nat := 17524614461899665408
def w383 : Nat := 307375364743889988
def w384 : Nat := 4611404544524353536
def w385 : Nat := 6072070850050544708
def w386 : Nat := 12605204747216924398
def w387 : Nat := 18446476673340607692
def w388 : Nat := 6148908828606156800
def w389 : Nat := 4294963200
def w390 : Nat := 1152657617521213440
def w391 : Nat := 61440
def w392 : Nat := 12682042725772536490
def w393 : Nat := 17293822573397606400
def w394 : Nat := 18446726485550100480
def w395 : Nat := 17293822573129297920
def w396 : Nat := 17339035178468679840
def w397 : Nat := 12320347725554711290
def w398 : Nat := 11574427655434465440
def w399 : Nat := 2863332090
def w400 : Nat := 17216886368671541998
def w401 : Nat := 18446687779573137612
def w402 : Nat := 18084955248588925690
def w403 : Nat := 18446727516610560240
def w404 : Nat := 4042260720
def w405 : Nat := 18446744069414646000
def w406 : Nat := 6148820867675934800
def w407 : Nat := 17361376567555584000
def w408 : Nat := 17361641481138340080
def w409 : Nat := 11574427655439687840
def w410 : Nat := 18084954904991562490
def w411 : Nat := 67555029244969200
def w412 : Nat := 5787125522518507520
def w413 : Nat := 18446550907555369040
def w414 : Nat := 11574427655439708400
def w415 : Nat := 13902824189954408688
def w416 : Nat := 52428
def w417 : Nat := 18084954904991541930
def w418 : Nat := 14757395255733783564
def w419 : Nat := 4278255360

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
def s0_d_3 : List (List Nat) := [[w0,w2,w3]]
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
def s1_d_3 : List (List Nat) := [[w0,w2,w3,w129],[w201,w0,w3,w1],[w0,w202,w3,w1],[w130,w0,w2,w3],[w0,w7,w27,w1],[w0,w2,w3,w203],[w0,w204,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w21,w0,w2,w3,w1],[w0,w2,w11,w3,w1],[w205,w0,w2,w3,w1],[w22,w0,w2,w3,w1],[w0,w7,w2,w3,w1],[w0,w2,w3,w27,w1],[w131,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (decHints s1_P 12 [73667993694565]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 7 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 7) (nx := s1_x_4) (decHints s1_P 24 [7735859502437740721,12955532018260347771,3031186783933]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 17215272259831787240
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768]
def s2_QM : List Nat := [1,2,4,16,256,4096]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [736]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 18369882614567726824
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_4 : SliceProp true s3_R s3_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_5 : SliceProp true s3_R s3_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_6 : SliceProp true s3_R s3_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_7 : SliceProp true s3_R s3_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(16557098929935,4,[0,1,3],false),(1095216660735,4,[0,1,2],false),(4222189076152335,4,[0,1,4],false),(1085102592571150095,5,[0,1,3,4],false),(281470681808895,5,[0,1,2,3],false),(71777214294589695,5,[0,1,2,4],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_7
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(1,0,1),(2,4,3)]),(0,[(0,0,1),(1,4,3)]),(0,[(0,0,3),(3,4,1)]),(0,[(1,0,2),(0,4,1)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,0,1),(2,4,2)]),(7,[]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2),(1,4,3)]),(0,[(3,2,3),(3,4,1)]),(0,[(3,1,3),(1,4,2)]),(0,[(0,2,3),(1,2,3)]),(0,[(1,0,1)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(0,[(3,0,1)]),(0,[(2,0,3)]),(0,[(1,0,3)]),(1,[(2,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,3)]),(1,[(1,0,3)]),(0,[(1,1,3)]),(0,[(0,1,3)]),(0,[(3,1,2)]),(1,[(0,1,2),(1,1,2)]),(1,[(2,1,2),(1,4,3)]),(1,[(3,2,3),(3,4,1)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,3)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[3,2],[0],[2,3,2],[0,2,3,2],[0,2],[2],[0,3,2],[2,3],[0,3],[3],[0,2,3]],[3,5,6,9,10,13,14,17,18,21,22,25,26,28],[0,1,2,4,8,12,16,20,24])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,512,1024,8192,16384,131072,262144,2097152,4194304,33554432,67108864,268435456]
def s3_QM : List Nat := [1,2,4,16,256,4096,65536,1048576,16777216]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 41 41 511 14 9 512 (ofL [18049651735527937,144397213884223496]) (ofL [1152921504606846975,1152921504606846975,63]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[5,4,0,1,2,6,13,22,3,41,19,7,61,30,42,44],[49,57,46,54,53,85,48,59,26,73,29,91,67,50,96,43],[64,45,28,68,200,300,55,306,84,14,82,15,16,63,87,65],[21,25,69,75,79,81,94,78,241,70,195,248,123,11,234,247],[97,52,109,60,567,20,51,23,24,574,56,578,62,66,27,71],[179,204,74,178,209,31,735,666,32,151,744,95,228,100,101,611],[168,104,105,92,103,72,39,117,142,166,191,217,266,193,122,291],[8,170,9,249,10,76,127,203,12,301,207,208,322,252,308,312],[88,17,18,265,562,173,434,566,698,242,635,699,180,175,701,572],[445,706,120,187,709,253,450,712,713,714,125,711,176,457,456,458],[459,585,137,588,718,762,632,697,708,132,271,727,598,535,145,211],[277,342,406,147,471,537,733,83,80,474,149,86,737,736,153,601],[89,800,177,608,58,285,222,33,288,34,796,614,90,489,751,102],[35,558,741,806,676,221,226,77,36,613,808,37,196,258,227,293],[294,47,229,230,355,356,233,360,298,358,359,143,296,297,236,367],[369,372,373,370,371,38,128,368,399,337,281,131,380,319,40,121],[106,93]]
def s3_d_3 : List (List Nat) := [[w11,w3,w132,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w11,w3,w1,w9,w133],[w50,w11,w27,w1,w4],[w11,w3,w70,w28,w23],[w11,w3,w134,w1,w4],[w0,w11,w3,w71,w206],[w83,w11,w27,w1,w4],[w0,w11,w3,w99,w28],[w0,w2,w3,w207,w84],[w208,w0,w2,w3,w1],[w43,w0,w2,w209,w1],[w0,w2,w210,w3,w4],[w0,w2,w3,w99,w84],[w58,w0,w2,w3,w211],[w212,w0,w2,w3,w1],[w58,w135,w0,w2,w3],[w213,w0,w2,w3,w1],[w136,w0,w2,w3,w59],[w43,w0,w2,w34,w1],[w0,w11,w3,w214,w23],[w0,w2,w3,w215,w23],[w216,w0,w2,w3,w1],[w44,w0,w2,w1,w100],[w0,w2,w3,w132,w23],[w217,w0,w3,w1,w4],[w101,w0,w2,w18,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 1) (nx := s3_x_3) (decHints s3_P 13 [42810659971510930]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 25 = s3_d_4.length := rfl
def s3_d_5_0 : List (List Nat) := [[w11,w3,w26,w27,w1,w4],[w11,w3,w1,w9,w28],[w44,w11,w3,w26,w1,w4],[w11,w3,w26,w1,w71,w4],[w0,w72,w11,w27,w1,w4],[w43,w0,w11,w3,w1,w28],[w0,w11,w3,w1,w28,w85],[w51,w0,w11,w27,w1,w4],[w0,w11,w3,w1,w218,w4],[w50,w2,w11,w3,w1,w4],[w0,w2,w11,w3,w1,w219],[w220,w0,w2,w11,w1,w4],[w0,w2,w72,w52,w1,w4],[w43,w0,w2,w3,w1,w84],[w0,w2,w11,w137,w1,w4],[w58,w0,w2,w11,w3,w1],[w44,w0,w3,w52,w1,w4],[w0,w2,w3,w1,w84,w85],[w51,w0,w2,w52,w1,w4],[w0,w2,w137,w1,w221,w4],[w0,w2,w3,w1,w222,w4],[w58,w0,w2,w3,w52,w1],[w58,w0,w2,w3,w1,w4],[w58,w0,w2,w3,w1],[w43,w223,w0,w2,w3,w1],[w0,w2,w3,w224,w1,w4],[w136,w0,w2,w3,w1,w4],[w43,w0,w2,w73,w3,w1],[w43,w51,w0,w2,w3,w1],[w0,w11,w3,w39,w1,w4],[w0,w2,w3,w225,w1,w4],[w226,w0,w2,w3,w1,w4],[w0,w2,w11,w6,w18,w4],[w0,w227,w11,w3,w1,w4],[w0,w2,w228,w3,w1,w4],[w0,w2,w229,w3,w1,w4],[w0,w2,w11,w3,w1,w100],[w0,w2,w11,w138,w1,w4],[w44,w0,w3,w27,w1,w4],[w44,w0,w26,w27,w1,w4],[w0,w2,w3,w1,w9,w133],[w50,w0,w2,w27,w1,w4],[w58,w0,w2,w3,w26,w1],[w0,w2,w3,w230,w1,w4],[w231,w0,w2,w3,w1,w4],[w44,w0,w2,w1,w18,w4],[w51,w44,w0,w2,w1,w4],[w0,w2,w3,w70,w28,w23],[w0,w2,w3,w134,w1,w4],[w50,w0,w2,w26,w1,w85],[w0,w2,w3,w1,w9,w139],[w0,w83,w2,w27,w1,w4],[w0,w2,w3,w99,w9],[w50,w0,w2,w3,w1,w232],[w233,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w4,w234],[w235,w0,w2,w3,w1,w4],[w0,w236,w2,w3,w1,w4],[w0,w2,w3,w237,w1,w4],[w238,w0,w2,w3,w1,w4],[w50,w0,w2,w3,w1,w23],[w101,w0,w2,w3,w1,w4],[w0,w2,w3,w239,w23],[w240,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5_0 : LevelN true s3_T 5 s3_d_5_0 := levelStep_fast (nl := 25) (nx := s3_x_4) (decHints s3_P 170 [3390175133041893936,288000702288834460,5409946684830720562,3744655963513151187,17671855811697328093,1118008982474063203,13948767085774569713,17661780337003339962,13102081890476928032,17775915289359981400,12744098450165940195,1201295828615017834,1086758186433889020,12866822957905749236,3841329357662736227,6153312437734020133,7353072186935203343,17908107721030300886,584620461952]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_d_5_1 : List (List Nat) := [[w241,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5_1 : LevelN true s3_T 5 s3_d_5_1 := levelStep_fast (nl := 25) (nx := s3_x_4) (decHints s3_P 0 []) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_d_5 : List (List Nat) := (s3_d_5_0 ++ s3_d_5_1)
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := (LevelN_append s3_l_5_0 s3_l_5_1)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 65 = s3_d_5.length := by decide +kernel
def s3_d_6 : List (List Nat) := [[w0,w11,w3,w27,w1,w4],[w0,w2,w72,w11,w3,w1,w4],[w0,w2,w11,w3,w52,w1,w4],[w0,w2,w3,w52,w1,w4],[w43,w0,w2,w11,w3,w1,w4],[w43,w0,w2,w3,w1,w4],[w140,w0,w2,w11,w3,w1,w4],[w0,w2,w11,w6,w3,w1,w4],[w0,w2,w11,w3,w1,w18,w4],[w51,w0,w2,w11,w3,w1,w4],[w0,w2,w3,w26,w27,w1,w4],[w0,w2,w3,w1,w9,w28],[w74,w0,w2,w26,w1,w4],[w0,w2,w3,w26,w52,w1,w4],[w44,w0,w2,w3,w26,w1,w4],[w44,w0,w2,w3,w1,w4],[w0,w2,w3,w26,w1,w71,w4],[w0,w2,w3,w1,w9,w85],[w51,w0,w2,w26,w1,w4],[w0,w2,w3,w26,w1,w141,w4],[w0,w2,w3,w1,w141,w4],[w50,w0,w2,w3,w26,w1,w4],[w50,w0,w2,w3,w1,w4],[w0,w2,w3,w26,w1,w4,w23],[w0,w142,w2,w3,w1,w4],[w0,w2,w3,w19,w1,w4],[w0,w2,w6,w18,w4],[w0,w2,w3,w1,w4,w139],[w0,w83,w2,w3,w1,w4],[w0,w2,w3,w1,w100],[w0,w2,w138,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 65) (nx := s3_x_5) (decHints s3_P 642 [11885608729301719603,2361276454098938703,13713413556533396000,4183586700996703675,5040477262809540082,15058928230335576847,17825077954691862427,2297106112509770480,1974465583711753712,17680955589738757215,15358174498185617158,2531922724146321142,2033082772119220274,14060011497910548662,869047897902479320,17590782986675537519,18428370613391261814,13578230771977252774,16641277181682523957,17333514328751603377,13526595750752976886,15204312810580858124,15842321681138001705,9167674293208592981,9180582160288445779,225798628348758007,535998836322533890,3879489966522307376,17636975762029721585,3612861832960109527,17702515393746167798,15172373091112835024,10334669349351650483,18239430016241889717,11021584770242270417,6525434662180544031,13326749577781494037,2251800745442316032,1230979218904449720,17374805034031586959,17366710411218514424,5910219093921886473,12327182448869495199,5464593623311983107,17600265598450477868,3410244578638382130,2307936485832080515,379522901283582583,4928659861002010640,3413763840598557171,14286900529637376005,1459053439930046,16212965938505335265,1243297159948803649,2576693136528065265,3794829804520993551,9314536123993635743,195377718987145697,1585865440180909120,941533832247788129,4115475679206559,16212975834109985249,15123442553843621441,16509652937940786385,4492305574152707585]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
theorem s3_n_6 : 31 = s3_d_6.length := rfl
def s3_d_7 : List (List Nat) := [[w0,w2,w11,w3,w1,w4],[w0,w2,w3,w26,w1,w4],[w74,w0,w2,w3,w1,w4],[w0,w2,w6,w3,w1,w4],[w0,w2,w3,w1,w18,w4],[w51,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_7 : LevelN true s3_T 7 s3_d_7 := levelStep_fast (nl := 31) (nx := s3_x_6) (decHints s3_P 395 [17501712670584354018,16398507714662294042,266613577897687794,3388588574829923148,12658204235024281441,14806547554668768107,12676223032653888437,15257962379846873807,6782458451786396202,5443505713595592944,5473025196012059703,4617807054436966983,13770742080014585375,2277687537204034550,346812636397388497,6917546620333601280,698060018053824512,640359090102591744,13509706036277338128,4468136112506453884,16154618503651803622,288237170821701219,6917603657468871936,1203305206531909190,1301929295842705868,17367282053150744859,1373987027319587291,338614118901813519,580983056077167712,1231947052819224064,932298036870971909,17734614371551686656,17155348187316268,14916014621684924619,85011233956233220,5655057726]) s3_cfg s3_l_6 s3_n_6 rfl (by decide +kernel)
def s3_x_7 := toC16 s3_d_7
theorem s3_n_7 : 6 = s3_d_7.length := rfl
def s3_d_8 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_8 : LevelN true s3_T 8 s3_d_8 := levelStep_fast (nl := 6) (nx := s3_x_7) (decHints s3_P 40 [16946151203382899346,11741812459901234098,6698757780445870547,17883614330590998461,101710956]) s3_cfg s3_l_7 s3_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 9 := lowSearch s3_B s3_l_8 (by decide +kernel)

def s4_T : Nat := 16908950244407421096
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,5,25,29,30],[1,2,9,14,17,22,26,28])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,33554432,536870912,1073741824]
def s4_QM : List Nat := [2,4,512,16384,131072,4194304,67108864,268435456]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 255 5 8 256 4311810305 1099511627775 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_6 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [114656]) s4_cfg (LevelN_nil true s4_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 12141889865927141504
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[7,11,13,15],[0,1,2,3,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [128,2048,8192,32768]
def s5_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 4095 4 12 4096 68736258049 281474976710655 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [992]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 16764905425042204840
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s6_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [992]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 16764834884499318912
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SliceProp true s7_R s7_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(18374686483949813760,4,[0,1,2],false),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(281470681808895,5,[0,1,2,3],false),(18374966859414961920,5,[0,1,2,4],false),(12297829382473034410,5,[1,2,3,4],false),(47851476196393130,4,[1,2,4],false),(187647121205930,4,[1,2,3],false),(71777214294589695,5,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_9
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1),(1,4,3)]),(3,[]),(4,[]),(5,[]),(2,[]),(6,[]),(7,[]),(8,[]),(9,[]),(2,[(0,0,3),(3,4,1)]),(1,[(0,0,2),(1,4,3)]),(1,[(0,0,3),(3,4,2)]),(1,[(0,0,2),(1,4,1)]),(2,[(1,0,2),(0,4,1)]),(1,[(1,0,2),(2,4,1)]),(1,[(1,0,3),(0,4,2)]),(1,[(1,0,2),(2,4,3)]),(1,[(0,0,1),(3,4,2)]),(1,[(1,0,1),(0,4,2)]),(1,[(1,0,1),(2,4,3)]),(1,[(0,1,2),(1,1,2)]),(1,[(2,1,2),(1,4,3)]),(1,[(2,1,3),(3,4,2)]),(1,[(3,1,2),(1,4,3)]),(1,[(3,1,3),(3,4,2)]),(1,[(0,2,3),(1,2,3)]),(1,[(2,2,3),(1,4,1)]),(2,[(3,2,3),(3,4,1)]),(1,[(2,0,1)]),(2,[(0,0,1)]),(1,[(0,0,1)]),(2,[(3,0,1)]),(1,[(0,0,3)]),(2,[(1,0,1)]),(2,[(0,0,2),(1,4,3)]),(2,[(0,0,3),(3,4,2)]),(1,[(0,0,2)]),(1,[(1,0,2)]),(2,[(1,0,3),(0,4,2)]),(2,[(1,0,2),(2,4,3)]),(1,[(2,0,3)]),(1,[(3,0,3)]),(1,[(3,0,2)]),(1,[(3,0,1)]),(2,[(2,0,1)]),(2,[(2,1,2)]),(1,[(2,1,2)]),(2,[(0,1,2)]),(1,[(1,1,2)]),(2,[(0,1,3)]),(1,[(0,1,3)]),(2,[(2,1,3)]),(1,[(3,1,2)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(2,[(0,0,2)]),(2,[(0,2,3),(1,2,3)]),(1,[(3,2,3)]),(2,[(1,0,2)]),(2,[(2,0,3)]),(2,[(3,0,2)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[1],[3],[],[1,3]],[7,11,13,15,19,21,23,27,29,30],[3,5,6,9,10,12,14,17,18,20,22,24,25,26,28])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [128,2048,8192,32768,524288,2097152,8388608,134217728,536870912,1073741824]
def s7_QM : List Nat := [8,32,64,512,1024,4096,16384,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 67 67 32767 10 15 32768 (ofL [35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1073741823]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[9,5,1,4,10,7,3,6,8,0,31,32,56,30,15,39],[67,86,93,203,206,49,53,254,85,87,12,13,17,18,89,82],[92,27,204,69,205,207,209,33,219,221,38,42,172,44,174,181],[55,57,2,76,70,11,81,90,29,102,136,139,208,140,211,34],[212,213,35,74,214,215,84,222,226,228,230,232,96,234,170,244],[78,177,247,79,46,48,248,52,250,252,185,183,255,257,258,191],[260,194,263,217,197,58,83,131,132,133,128,164,75,179,186,188],[198,199,200,65,14,16,19,20,21,22,23,24,25,26,28,210],[143,73,80,285,286,223,292,36,227,37,155,159,297,225,231,165],[303,236,305,233,40,41,238,307,240,43,241,308,45,243,242,175],[245,178,246,47,50,51,251,54,256,121,261,328,329,264,334,218],[229,59,267,332,259,338,60,163,167,120,119,168,169,77,171,224],[130,61,182,62,235,63,189,190,192,193,138,195,148,146,147,196],[149,152,249,253,173,180,202,64,156,108,113,162,66,91,68,94],[95,97,98,99,111,110,100,101]]
def s7_d_4 : List (List Nat) := [[w53,w0,w3,w1,w75],[w86,w0,w2,w3,w75],[w86,w242,w0,w2,w3],[w243,w0,w3,w1,w4],[w244,w2,w3,w1,w4],[w245,w0,w2,w3,w1],[w143,w0,w2,w3,w246],[w144,w0,w2,w3,w59],[w87,w0,w13,w3,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [153]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 9 = s7_d_4.length := rfl
def s7_d_5_0 : List (List Nat) := [[w53,w21,w0,w3,w1,w4],[w21,w0,w2,w3,w1,w75],[w53,w45,w0,w3,w1,w4],[w76,w45,w2,w3,w1,w4],[w45,w0,w2,w3,w1,w75],[w86,w45,w0,w2,w3,w4],[w53,w21,w35,w3,w1,w4],[w53,w35,w0,w7,w1,w4],[w63,w53,w0,w3,w1,w4],[w21,w35,w0,w7,w1,w4],[w21,w35,w7,w1,w4],[w21,w7,w20,w3,w1,w4],[w76,w21,w7,w3,w1,w4],[w247,w0,w2,w3,w1,w4],[w248,w0,w2,w3,w1,w4],[w21,w0,w102,w3,w1,w4],[w249,w0,w2,w3,w1,w4],[w250,w0,w2,w3,w1,w4],[w21,w145,w2,w3,w1,w4],[w21,w0,w103,w3,w1,w4],[w251,w0,w2,w3,w1,w4],[w252,w0,w2,w3,w1,w4],[w63,w253,w0,w2,w3,w1],[w0,w7,w2,w3,w1,w146],[w147,w0,w7,w2,w3,w4],[w0,w2,w254,w3,w1,w4],[w104,w0,w102,w2,w3,w4],[w0,w148,w2,w3,w1,w4],[w255,w0,w2,w3,w1,w4],[w0,w7,w88,w3,w1,w4],[w0,w7,w2,w3,w105,w4],[w149,w0,w7,w2,w3,w1],[w150,w0,w2,w3,w1,w4],[w0,w148,w88,w3,w1,w4],[w150,w0,w2,w46,w1,w4],[w256,w0,w2,w3,w1,w4],[w257,w0,w2,w3,w1,w4],[w151,w0,w7,w3,w1,w4],[w0,w2,w258,w3,w1,w4],[w0,w7,w2,w3,w1,w75],[w86,w0,w7,w2,w3,w4],[w45,w2,w20,w3,w1,w4],[w0,w7,w2,w259,w3,w4],[w260,w0,w7,w2,w3,w1],[w76,w89,w2,w3,w1,w4],[w0,w36,w2,w3,w152,w4],[w0,w7,w2,w3,w1,w261],[w0,w7,w2,w3,w262,w4],[w153,w263,w0,w2,w3,w1],[w0,w7,w2,w3,w1,w264],[w0,w265,w7,w2,w3,w4],[w0,w7,w2,w3,w59,w23],[w0,w266,w2,w3,w1,w4],[w144,w0,w2,w3,w1,w4],[w0,w7,w103,w3,w1,w4],[w0,w267,w2,w3,w1,w4],[w0,w268,w2,w3,w1,w4],[w87,w0,w13,w3,w1,w4],[w87,w0,w2,w3,w1,w23],[w0,w2,w3,w154,w1,w4],[w0,w13,w2,w73,w3,w23],[w0,w13,w2,w269,w3,w4],[w270,w0,w2,w3,w1,w4],[w271,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 9) (nx := s7_x_4) (decHints s7_P 128 [10789976938285217746,1329238235408971371,9606496938565464690,1550681079492407848,10489992732028742979,2054896211822322611,4574944051546370348,16427956944255579083,10418177033070464831,13850475147752173903,8865252154132072309,2604752]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w272,w0,w2,w3,w1,w4],[w273,w0,w2,w3,w1,w4],[w274,w0,w2,w3,w1,w4],[w275,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 9) (nx := s7_x_4) (decHints s7_P 1 [0]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5 : List (List Nat) := (s7_d_5_0 ++ s7_d_5_1)
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append s7_l_5_0 s7_l_5_1)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 68 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := [[w45,w21,w0,w2,w3,w1,w4],[w45,w0,w2,w3,w1,w4],[w53,w35,w0,w2,w3,w1,w4],[w53,w0,w2,w3,w1,w4],[w21,w0,w2,w3,w1,w129,w4],[w276,w21,w0,w2,w3,w1,w4],[w21,w35,w0,w2,w3,w1,w4],[w21,w35,w2,w3,w1,w4],[w22,w35,w2,w3,w1,w4],[w21,w0,w7,w3,w1,w4],[w63,w35,w0,w2,w3,w1,w4],[w21,w0,w2,w3,w1,w4,w23],[w277,w0,w2,w3,w1,w4],[w278,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w146],[w147,w0,w2,w3,w4],[w104,w0,w7,w2,w3,w1,w4],[w63,w279,w0,w2,w3,w1],[w0,w7,w2,w3,w1,w70,w4],[w0,w88,w2,w3,w1,w4],[w0,w88,w3,w1,w4],[w0,w2,w3,w105,w4],[w149,w0,w2,w3,w1],[w155,w0,w7,w2,w3,w1,w4],[w151,w0,w2,w3,w1,w4],[w64,w0,w7,w2,w3,w1,w4],[w45,w0,w7,w2,w3,w1,w4],[w0,w7,w2,w20,w3,w1,w4],[w76,w0,w7,w2,w3,w1,w4],[w76,w0,w2,w3,w1,w4],[w89,w0,w7,w2,w3,w1,w4],[w0,w36,w7,w2,w3,w1,w4],[w0,w7,w2,w3,w1,w152,w4],[w153,w0,w7,w2,w3,w1,w4],[w143,w0,w7,w2,w3,w1,w4],[w0,w7,w2,w3,w59,w1,w4],[w0,w7,w2,w3,w1,w4,w23],[w90,w0,w7,w2,w3,w1,w4],[w87,w0,w2,w3,w1,w4],[w63,w0,w2,w73,w3,w1],[w0,w13,w2,w73,w3,w1,w4],[w0,w13,w2,w3,w4,w23],[w280,w0,w2,w3,w1,w4],[w0,w102,w2,w3,w1,w4],[w0,w2,w3,w59,w23],[w145,w0,w2,w3,w1,w4],[w0,w103,w2,w3,w1,w4],[w0,w281,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 68) (nx := s7_x_5) (decHints s7_P 848 [11208518824755770039,3688464632790096939,7359150366910316815,2829663271064637810,4926994072303475826,816542074332559542,9548774023866045199,5832690980170966826,2357158830197076594,9609175340999056322,2816748778283369816,8579964793143734546,11599318911282543127,9823796277345407217,3527045248992965876,17055399235496720454,3031247396165187665,6530748755451523234,5726226829373753477,12484251400576971531,16429136939788256870,656979897112842481,301180303997534692,16496911174754231774,15059842600750409228,6865281430428254303,7393048425113347393,2314651428542418691,7931421830795981087,7225501351260159759,3596157514157436959,8499334517637578261,5900593479995523555,2059818247481523731,1432177949785604576,3180097557170086942,956597674913745503,3514487193480536338,6800389197197878787,2099556070884529765,4401983592415299319,18058099648965833327,8138693598856147265,8175992788269494130,3135061759870220066,6931886962234260123,13450316473821214276,2279376043070922512,12030969413095107339,17562832334472141855,689269477871656929,3544128607148139523,14663279629374838515,1760173187815977712,8225546750218495617,7791037121513939432,7248392170045372150,8504536651641530504,392640228749623423,3486313979980034789,3459652891079485723,8579488171469996787,17524442064861152353,6339413819327508866,13133730677098939187,360391707500690106,7811483437715641088,2175399011785150944,8876445272604095232,5764679081990931191,6144111877889416897,17427861094768268419,17830084296291971538,3580976468234285794,9331885622336615491,3686899396583306120,10837406580680434178,99]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 48 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w21,w0,w2,w3,w1,w4],[w22,w0,w2,w3,w1,w4],[w104,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w70,w4],[w155,w0,w2,w3,w1,w4],[w64,w0,w2,w3,w1,w4],[w0,w7,w2,w3,w1,w4],[w0,w13,w2,w3,w1,w4],[w63,w0,w2,w3,w1,w4],[w0,w2,w3,w59,w1,w4],[w0,w2,w3,w1,w4,w23],[w90,w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 48) (nx := s7_x_6) (decHints s7_P 749 [14386643730456252898,9246989494407682520,17383373960224503798,9318318435468517144,16321856845152854401,6040878028704107089,9363389830712598056,6994443237571244305,6476913020954141202,144118487119423518,1481410529075343106,6410344131251527697,5841168790067680533,2166172253230985553,9286688378321374511,5588422321370957977,1697593395850415947,3467351777229279279,8174333979627270403,15425168486528389608,4919731870208630303,4632030588164391490,1736164147995886403,17353283478814594325,10764804353141575048,16241181294044939865,17397811153353122083,13697154094577226136,16153753199344295440,2251930841652865,15633172006214826895,2195741342759526031,3441581620861391423,445608041556947966,7106408835314561183,8278290799785886623,17816068555882264546,5900368691824951401,565279173238814,18014545203103495,945507448796865120,4917931325675772299,8391406936379048257,11479147973477158068,4920920814441249673,5449181728271134246,1153025242634151492,4568090796076568656,2346410591805634005,16172585072600179168,2164760275060792929,3483603946601297213,1373865438186209331,13842802953821295411,13562102428049879863,17727069638109639459,8301106055541441761,1158516018143479296,8070462558695325776,5766266904590348400,12640887230643396608,10511511782246188753,26810401888]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
theorem s7_n_7 : 12 = s7_d_7.length := rfl
def s7_d_8 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 12) (nx := s7_x_7) (decHints s7_P 40 [8879681700246987439,6554087456771339439,3364887053319469839,17841845006978708075,16058903588840404906,12]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 18368211356893118184
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[1,0],[],[0,1,2],[0,1,2,1],[1,2],[1,2,1],[2],[1],[2,1],[0,1],[0,2,1],[1,0,2,1]],[3,5,6,7,9,10,11,12,13,14,15],[0,1,2,4,8])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s8_QM : List Nat := [1,2,4,16,256]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 31 11 5 32 1162219258676257 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,1,0,3,13,4,7,10,16,19,8,24,23,9,5,11],[12,14,15]]
def s8_d_3 : List (List Nat) := [[w0,w27,w71,w18],[w135,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 3 [274]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w2,w3,w70,w71],[w0,w2,w3,w52,w1],[w130,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 6 [6488325]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w2,w11,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 23 [1808195267687616992,3483674741666]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 1 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 1) (nx := s8_x_5) (decHints s8_P 24 [1370695314347983792,888071216894484]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 17215265353524373664
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,7,[0,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[5,11,14,19,21,22,25,26],[1,3,4,6,9,10,12,17,18])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,2048,16384,524288,2097152,4194304,33554432,67108864]
def s9_QM : List Nat := [2,8,16,64,512,1024,4096,131072,262144]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_7 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [94176]) s9_cfg (LevelN_nil true s9_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 18368774315436605162
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s10_QM : List Nat := [1,4,16,256]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [992]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 18446461426206703342
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,5,6,9,10,12,17,18,20,24],[0,4,8,16])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,32,64,512,1024,4096,131072,262144,1048576,16777216]
def s11_QM : List Nat := [1,16,256,65536]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 11 4 16 1172812402961 17592186044415 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [3808]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 16927599988843408000
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[7,11,13,14,19,21,22],[3,5,6,10,12,18,20])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [128,2048,8192,16384,524288,2097152,4194304]
def s12_QM : List Nat := [8,32,64,1024,4096,262144,1048576]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 7 7 128 4432676798593 562949953421311 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2016]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 18368756723250556650
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,3,5,6,10,25,26,28],[0,2,4,12,20,24])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,1024,33554432,67108864,268435456]
def s13_QM : List Nat := [1,4,16,4096,1048576,16777216]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 8 6 64 4467856773185 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [3040]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 18374403806382194408
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,5,6,9,10,12,17,18,20],[1,2,4,8,16])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32,64,512,1024,4096,131072,262144,1048576]
def s14_QM : List Nat := [2,4,16,256,65536]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 9 5 32 1134979744801 35184372088831 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_7 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [114656]) s14_cfg (LevelN_nil true s14_T 6) rfl rfl (by decide +kernel)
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
def s15_d_3 : List (List Nat) := [[w282,w2,w3,w1],[w21,w35,w7,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 3 [1]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w45,w0,w2,w3,w1],[w156,w0,w2,w3,w1],[w21,w35,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 6 [4268403]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w21,w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 25 [1153065773936410625,1215755755664]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 1 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 1) (nx := s15_x_5) (decHints s15_P 24 [1586115548755791915,38644793559826]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 18368756722982119552
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (13245679143948,4,[0,3,5],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (5787213827046133840,6,[1,3,4,5],false) := mkSlice (w := 4) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (17361641481138401520,9,[0,1,3,4,5],false) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (3472328296227680304,6,[0,3,4,5],false) := mkSlice (w := 4) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (3689348814741910323,7,[0,4,5,2,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (75058848482372,4,[2,3,5],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (6148914691236517205,9,[1,2,3,4,5],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (281470681808895,8,[0,1,5,2,3],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (4294967295,8,[0,1,4,2,3],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (12297829382473034410,6,[4,5,1,2,3],false) := mkSlice (w := 1) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (1085102592571150095,6,[0,1,3,4,5],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (1030792151280,4,[0,1,5],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (876173328588,4,[0,2,5],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (6148820866244280320,4,[1,2,3],false) := mkSlice (w := 48) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (71777214294589695,6,[0,1,2,4,5],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SliceProp true s16_R s16_T (18446744069414584320,6,[0,1,2,3,4],false) := mkSlice (w := 32) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_20 : SliceProp true s16_R s16_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_21 : SliceProp true s16_R s16_T (18446462603027742720,6,[0,1,2,3,5],false) := mkSlice (w := 16) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_22 : SliceProp true s16_R s16_T (14757395258967641292,8,[0,2,3,4,5],false) := mkSlice (w := 2) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_23 : SliceProp true s16_R s16_T (18374966859414961920,9,[0,1,2,4,5],false) := mkSlice (w := 8) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_24 : SliceProp true s16_R s16_T (6124988953138320640,6,[1,2,4,5],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_25 : SliceProp true s16_R s16_T (225176545447116,7,[0,2,3,5],false) := mkSlice (w := 2) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_26 : SliceProp true s16_R s16_T (65535,7,[0,1,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_27 : SliceProp true s16_R s16_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_28 : SliceProp true s16_R s16_T (3435973836,7,[0,2,3,4],false) := mkSlice (w := 2) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_29 : SliceProp true s16_R s16_T (3674993371882992384,6,[0,2,4,5],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_30 : SliceProp true s16_R s16_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_31 : SliceProp true s16_R s16_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_32 : SliceProp true s16_R s16_T (16492674420480,4,[0,1,5],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_33 : SliceProp true s16_R s16_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(13245679143948,4,[0,3,5],false),(202116108,4,[0,3,4],false),(61680,4,[0,1,3],false),(5787213827046133840,6,[1,3,4,5],false),(17361641481138401520,9,[0,1,3,4,5],false),(3472328296227680304,6,[0,3,4,5],false),(3689348814741910323,7,[0,4,5,2,3],false),(75058848482372,4,[2,3,5],false),(6148914691236517205,9,[1,2,3,4,5],false),(281470681808895,8,[0,1,5,2,3],false),(4294967295,8,[0,1,4,2,3],false),(1145324612,4,[2,3,4],false),(12297829382473034410,6,[4,5,1,2,3],false),(1085102592571150095,6,[0,1,3,4,5],false),(15728880,4,[0,1,4],false),(1030792151280,4,[0,1,5],false),(876173328588,4,[0,2,5],false),(6148820866244280320,4,[1,2,3],false),(71777214294589695,6,[0,1,2,4,5],false),(18446744069414584320,6,[0,1,2,3,4],false),(43690,4,[1,2,3],false),(18446462603027742720,6,[0,1,2,3,5],false),(14757395258967641292,8,[0,2,3,4,5],false),(18374966859414961920,9,[0,1,2,4,5],false),(6124988953138320640,6,[1,2,4,5],false),(225176545447116,7,[0,2,3,5],false),(65535,7,[0,1,2,3],false),(251662080,4,[0,1,4],false),(3435973836,7,[0,2,3,4],false),(3674993371882992384,6,[0,2,4,5],false),(65280,4,[0,1,2],false),(13369548,4,[0,2,4],false),(16492674420480,4,[0,1,5],false),(52428,4,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_33
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(3,1,3),(1,4,2)]),(4,[]),(5,[]),(3,[(2,2,3),(1,4,1)]),(3,[(2,1,2),(1,4,3)]),(3,[(0,1,2),(1,1,2)]),(3,[(0,2,3),(1,2,3)]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(5,[(1,2,3)]),(21,[]),(5,[(2,2,3)]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(26,[(0,1,2)]),(25,[(1,0,3),(2,4,1)]),(28,[(1,0,3),(2,4,2)]),(24,[(0,0,1)]),(30,[]),(31,[]),(5,[(1,0,2)]),(5,[(1,0,2),(2,4,3)]),(26,[(0,2,3),(3,4,0)]),(32,[]),(33,[]),(5,[(1,0,1)]),(25,[(1,1,2)]),(8,[(0,1,2),(1,0,3)]),(29,[(1,2,3)]),(29,[(2,2,3)]),(8,[(0,1,2),(1,5,0)]),(3,[(1,2,3)]),(3,[(0,0,1)]),(8,[(0,0,2),(0,5,1)]),(8,[(0,0,2),(3,5,1)]),(8,[(0,0,1),(1,5,4)]),(8,[(0,0,1),(2,5,3)]),(29,[(1,0,2)]),(8,[(0,0,1),(0,0,2)]),(8,[(1,3,4),(0,0,1)]),(4,[(1,0,4),(1,3,4)]),(28,[(1,0,3)]),(4,[(1,0,3),(1,5,4)]),(4,[(1,0,3),(2,5,4)]),(28,[(1,0,1)]),(8,[(0,1,2),(1,0,4)]),(5,[(1,0,3)]),(29,[(1,0,2),(2,4,3)]),(8,[(0,1,2),(3,5,0)]),(8,[(0,1,2),(1,5,4)]),(26,[(0,2,3)]),(4,[(1,0,4),(1,2,4)]),(8,[(0,1,2),(0,5,3)]),(4,[(3,2,3),(1,0,3)]),(4,[(1,0,3),(1,5,2)]),(8,[(0,1,2),(2,5,3)]),(4,[(1,0,3),(2,5,2)]),(8,[(0,1,2),(3,5,3)]),(4,[(1,0,3),(1,2,4)]),(8,[(0,1,2),(1,3,4)]),(23,[(1,0,4),(1,3,4)]),(8,[(0,1,2),(0,3,4)]),(4,[(2,3,4),(1,0,3)]),(8,[(0,1,2),(3,3,4)]),(23,[(1,0,3),(1,5,4)]),(8,[(2,3,4),(0,1,2)]),(23,[(1,0,3),(2,5,4)]),(4,[(1,0,4),(2,5,2)]),(8,[(0,1,3),(1,3,4)]),(8,[(0,0,1),(1,5,3)]),(8,[(0,0,1),(2,5,4)]),(26,[(0,2,3),(0,4,1)]),(26,[(0,1,3),(3,4,2)]),(26,[(0,1,2),(0,1,3)]),(26,[(0,1,2),(0,2,3)]),(4,[(1,1,3),(2,5,0)]),(4,[(3,1,3),(1,5,0)]),(23,[(1,0,2),(3,1,2)]),(8,[(0,1,2),(2,5,0)]),(4,[(1,0,2),(3,1,2)]),(4,[(1,0,2),(1,1,2)]),(8,[(0,1,2),(0,5,0)]),(8,[(0,1,2),(1,5,3)]),(4,[(1,0,2),(1,2,3)]),(8,[(0,1,2),(0,5,4)]),(4,[(2,2,4),(1,0,2)]),(4,[(1,0,2),(1,5,3)]),(4,[(1,0,2),(2,5,4)]),(8,[(0,1,2),(2,5,4)]),(4,[(1,0,2),(1,3,4)]),(4,[(1,1,2),(2,5,0)]),(26,[(0,2,3),(3,4,1)]),(4,[(3,1,2),(1,5,0)]),(4,[(0,2,3),(1,5,0)]),(4,[(0,2,3),(1,2,3)]),(23,[(1,2,4),(0,2,4)]),(4,[(1,2,4),(0,2,4)]),(4,[(1,3,4),(1,5,2)]),(4,[(2,2,3),(1,5,4)]),(23,[(2,2,4),(1,5,3)]),(23,[(2,2,4),(1,5,0)]),(4,[(2,2,4),(3,5,3)]),(4,[(3,2,3),(1,5,0)]),(4,[(3,2,3),(1,5,4)]),(4,[(3,2,4),(3,5,3)]),(4,[(0,3,4),(1,5,0)]),(4,[(0,3,4),(1,3,4)]),(4,[(2,3,4),(1,5,0)]),(4,[(2,3,4),(1,5,2)]),(23,[(3,3,4),(3,5,2)]),(4,[(1,0,1)]),(8,[(0,0,1)]),(8,[(3,0,1)]),(8,[(1,0,3)]),(8,[(3,0,3)]),(8,[(0,1,2)]),(29,[(2,1,3)]),(4,[(1,0,2)]),(23,[(3,0,2)]),(4,[(1,0,3)]),(8,[(2,1,3)]),(4,[(3,0,4)]),(8,[(0,1,4)]),(8,[(2,1,4)]),(8,[(0,0,2)]),(8,[(0,0,3)]),(8,[(1,0,4)]),(29,[(1,0,3)]),(23,[(1,0,3)]),(8,[(0,1,3)]),(26,[(0,0,2)]),(4,[(1,0,4)]),(8,[(1,3,4)]),(8,[(0,3,4)]),(23,[(2,3,4),(1,0,3)]),(8,[(3,3,4)]),(8,[(2,3,4)]),(4,[(3,0,3)]),(22,[(1,0,1)]),(23,[(3,1,2)]),(28,[(1,1,3)]),(4,[(1,1,3)]),(8,[(0,0,1),(0,1,2)]),(8,[(2,1,4),(0,0,2)]),(4,[(1,3,4)]),(8,[(0,0,3),(1,5,4)]),(8,[(0,0,4),(3,5,3)]),(23,[(1,1,3),(2,5,0)]),(8,[(1,0,3),(0,5,1)]),(8,[(2,0,4),(0,1,2)]),(23,[(3,1,3),(1,5,0)]),(4,[(3,1,4)]),(4,[(3,1,3)]),(23,[(1,0,2)]),(4,[(3,1,2)]),(4,[(1,1,2)]),(4,[(2,2,3)]),(23,[(2,2,3)]),(23,[(0,2,3)]),(4,[(1,2,3)]),(23,[(1,2,3)]),(23,[(0,2,4)]),(4,[(0,2,4)]),(23,[(2,2,4)]),(4,[(1,2,4)]),(4,[(3,2,3)]),(4,[(0,3,4)]),(23,[(1,3,4)]),(4,[(2,3,4)]),(4,[(1,1,4)]),(8,[(2,2,3),(3,5,0)]),(8,[(2,2,3),(3,5,1)]),(4,[(3,3,4)]),(23,[(0,3,4),(1,5,0)]),(8,[(0,3,4),(1,3,4)]),(23,[(0,3,4),(1,3,4)]),(23,[(2,3,4),(1,5,0)]),(23,[(1,0,1)]),(23,[(3,0,3)]),(23,[(1,1,3)]),(8,[(2,0,4)]),(23,[(3,1,3)]),(23,[(0,3,4)]),(23,[(2,3,4)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[4],[2],[2,4]],[7,11,13,14,17,19,21,22,25,26,29,30,33,35,37,38,41,42,45,46,51,53,54,57,58,60],[1,2,3,4,5,6,9,10,12,18,20,24,28,34,36,40,44,50,52,56])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [128,2048,8192,16384,131072,524288,2097152,4194304,33554432,67108864,536870912,1073741824,8589934592,34359738368,137438953472,274877906944,2199023255552,4398046511104,35184372088832,70368744177664,2251799813685248,9007199254740992,18014398509481984,144115188075855872,288230376151711744,1152921504606846976]
def s16_QM : List Nat := [2,4,8,16,32,64,512,1024,4096,262144,1048576,16777216,268435456,17179869184,68719476736,1099511627776,17592186044416,1125899906842624,4503599627370496,72057594037927936]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 207 207 1048575 26 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1048577]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,18,6,17,25,22,12,3,32,33,11,24,35,36,27,14],[29,1,23,5,13,16,15,31,30,21,46,20,2,42,19,73],[41,34,138,142,146,47,64,134,26,37,65,133,186,207,216,209],[43,222,40,56,215,217,210,231,235,246,167,208,214,223,233,234],[236,240,141,225,211,213,219,226,227,228,237,238,250,253,66,71],[283,212,218,220,221,229,255,270,87,140,232,265,320,278,241,247],[249,62,63,274,326,122,151,164,224,239,259,260,319,45,342,245],[251,252,57,61,267,272,269,277,279,266,284,302,313,478,337,340],[347,155,176,179,189,230,261,39,314,322,288,321,243,48,248,254],[257,350,375,408,268,282,280,289,290,295,299,308,305,311,323,327],[328,331,129,135,136,137,271,152,156,353,159,468,191,195,275,38],[242,244,256,349,53,362,363,374,376,377,60,387,390,262,263,405],[415,83,281,89,294,296,445,306,310,316,317,318,325,329,330,475],[334,335,333,481,341,144,303,148,300,162,175,181,182,190,805,197],[28,258,44,51,354,355,360,370,512,264,67,69,418,412,82,422],[85,285,287,572,425,292,293,297,298,92,361,447,304,307,454,386],[312,499,98,99,461,273,332,121,324,480,128]]
def s16_d_4 : List (List Nat) := [[w10,w65,w6,w66,w14],[w0,w10,w6,w66,w283],[w157,w0,w10,w6,w158],[w284,w0,w6,w4,w5],[w10,w65,w60,w9,w5],[w0,w10,w60,w285,w5],[w157,w0,w10,w60,w5],[w10,w65,w19,w4,w40],[w0,w10,w286,w4,w40],[w287,w0,w10,w4,w40],[w10,w65,w77,w24,w5],[w0,w10,w288,w24,w5],[w289,w0,w10,w24,w5],[w10,w65,w6,w37,w8],[w0,w10,w6,w159,w8],[w160,w0,w10,w6,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 12 [13843057004169834496,1]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 16 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w54,w0,w7,w6,w4,w5],[w41,w0,w7,w13,w4,w5],[w32,w0,w10,w9,w24,w5],[w0,w10,w6,w4,w14,w47],[w0,w10,w6,w66,w14],[w32,w0,w10,w4,w61,w5],[w29,w0,w10,w6,w4,w106],[w0,w10,w6,w4,w5,w107],[w0,w2,w6,w290,w4,w5],[w108,w0,w10,w6,w4,w5],[w0,w10,w6,w4,w109,w5],[w0,w2,w6,w291,w4,w5],[w110,w0,w10,w6,w4,w5],[w32,w0,w10,w4,w5,w25],[w16,w0,w10,w6,w4,w25],[w16,w0,w10,w6,w9,w8],[w0,w10,w60,w9,w5],[w16,w0,w10,w6,w4,w15],[w16,w0,w2,w6,w161,w4],[w292,w0,w2,w6,w4,w5],[w41,w0,w10,w6,w4,w5],[w0,w10,w6,w111,w4,w5],[w29,w0,w10,w19,w4,w25],[w0,w10,w19,w4,w5,w47],[w0,w10,w19,w4,w40],[w0,w10,w6,w4,w112,w5],[w113,w0,w10,w6,w4,w5],[w29,w0,w10,w6,w4,w8],[w0,w10,w77,w24,w5],[w114,w0,w10,w6,w4,w5],[w0,w10,w6,w37,w8],[w10,w65,w3,w1,w37,w8],[w0,w10,w3,w1,w159,w8],[w160,w0,w10,w3,w1,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 16) (nx := s16_x_4) (decHints s16_P 87 [7728192297208146800,2934290735025885035,17946680689641063101,7710339541000810509,1220605999295007595,13164025944836931807,7718616710716915718,17297880869489811307,2241697629866090369,10518191075185526489,7150592]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 34 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w2,w20,w3,w1,w4,w30,w15],[w16,w2,w20,w3,w1,w78,w5],[w2,w20,w3,w1,w4,w14,w79],[w2,w20,w3,w1,w9,w30,w8],[w293,w0,w2,w3,w1,w4,w5],[w55,w0,w2,w3,w1,w162,w8],[w12,w55,w0,w2,w3,w1,w8],[w0,w7,w13,w6,w4,w14,w8],[w0,w7,w13,w6,w4,w5,w15],[w16,w0,w7,w13,w6,w4,w5],[w54,w0,w7,w3,w1,w4,w5],[w54,w0,w2,w6,w3,w4,w5],[w41,w0,w7,w2,w1,w4,w5],[w294,w0,w2,w1,w4,w5,w15],[w91,w54,w0,w2,w3,w4,w5],[w0,w7,w80,w48,w1,w4,w5],[w32,w0,w2,w18,w9,w24,w5],[w0,w2,w6,w18,w4,w14,w47],[w0,w2,w6,w18,w66,w14],[w32,w0,w2,w18,w4,w61,w5],[w29,w295,w0,w2,w3,w1,w4],[w29,w0,w2,w6,w18,w4,w106],[w0,w2,w6,w18,w4,w5,w107],[w108,w0,w2,w6,w18,w4,w5],[w0,w2,w6,w18,w4,w109,w5],[w110,w0,w2,w6,w18,w4,w5],[w32,w0,w2,w18,w4,w5,w25],[w16,w0,w2,w6,w18,w4,w25],[w16,w0,w2,w6,w18,w9,w8],[w0,w2,w60,w18,w9,w5],[w16,w41,w0,w2,w3,w1,w4],[w16,w0,w2,w6,w18,w4,w15],[w41,w0,w2,w6,w18,w4,w5],[w131,w41,w0,w2,w3,w4,w5],[w0,w2,w6,w48,w163,w4,w5],[w0,w2,w6,w111,w18,w4,w5],[w16,w0,w10,w3,w1,w9,w8],[w16,w0,w10,w3,w1,w4,w15],[w16,w0,w2,w3,w1,w161,w4],[w0,w7,w13,w6,w4,w296,w5],[w297,w0,w7,w13,w6,w4,w5],[w29,w0,w2,w19,w18,w4,w25],[w0,w2,w19,w18,w4,w5,w47],[w0,w2,w19,w18,w4,w40],[w0,w2,w6,w18,w4,w112,w5],[w113,w0,w2,w6,w18,w4,w5],[w29,w0,w2,w6,w18,w4,w8],[w0,w2,w77,w18,w24,w5],[w114,w0,w2,w6,w18,w4,w5],[w0,w2,w6,w18,w37,w8],[w0,w10,w3,w1,w37,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 34) (nx := s16_x_5) (decHints s16_P 199 [2047936840454244266,1081657998249296043,15074393420756865472,17564292220405398900,4323522072541883280,1126173367939563580,10048088031421386785,10516213128112091377,14114317450564627819,17874737411715936448,12745452766303849408,2046455090045826774,2088016864223083,13838665278055779345,3526866025137045696,12682348486105239296,868069777564763830,13961686958054730496,13970179436063951873,720821139823247552,1147017195397693888,7913098933496591]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 51 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w0,w2,w3,w1,w4,w298],[w0,w2,w6,w3,w1,w4,w164,w8],[w0,w2,w6,w3,w1,w4,w5,w165],[w166,w0,w2,w6,w3,w1,w4,w5],[w167,w22,w0,w3,w1,w4,w5],[w22,w0,w2,w3,w1,w4,w40],[w0,w2,w3,w1,w4,w299],[w0,w168,w2,w3,w1,w4,w5],[w17,w0,w300,w2,w1,w4,w5],[w169,w0,w2,w3,w1,w8],[w92,w17,w0,w2,w1,w8],[w2,w20,w3,w1,w4,w14,w30],[w2,w20,w3,w1,w4,w9,w5,w30],[w67,w7,w2,w20,w3,w1,w4,w14],[w7,w2,w20,w3,w1,w4,w14,w8],[w7,w2,w20,w3,w1,w4,w5,w15],[w16,w7,w2,w20,w3,w1,w4,w5],[w2,w20,w46,w1,w4,w5],[w0,w36,w2,w3,w1,w4,w14,w8],[w0,w36,w2,w3,w1,w4,w5,w15],[w16,w0,w36,w2,w3,w1,w4,w5],[w56,w0,w2,w3,w1,w4,w14,w8],[w56,w0,w2,w3,w1,w4,w5,w15],[w16,w56,w0,w2,w3,w1,w4,w5],[w0,w7,w2,w3,w1,w4,w30,w15],[w16,w0,w7,w2,w3,w1,w78,w5],[w0,w7,w2,w3,w1,w4,w14,w79],[w67,w0,w7,w2,w3,w1,w4,w170],[w0,w7,w2,w3,w1,w4,w170,w8],[w0,w7,w2,w3,w1,w4,w5,w301],[w302,w0,w7,w2,w3,w1,w4,w5],[w0,w7,w2,w3,w1,w4,w303,w5],[w55,w0,w2,w3,w1,w4,w5,w162],[w55,w0,w13,w2,w3,w1,w5,w8],[w12,w55,w0,w2,w3,w1,w4,w5],[w55,w0,w2,w3,w1,w5,w8],[w0,w7,w2,w3,w1,w9,w30,w8],[w0,w7,w13,w6,w4,w9,w5],[w0,w7,w13,w3,w1,w4,w14,w8],[w0,w7,w13,w3,w1,w4,w5,w15],[w16,w0,w7,w13,w3,w1,w4,w5],[w0,w7,w2,w6,w1,w4,w14,w8],[w0,w7,w2,w6,w1,w4,w5,w15],[w16,w0,w7,w2,w6,w1,w4,w5],[w0,w2,w3,w304,w1,w4,w5],[w0,w168,w2,w3,w1,w4,w5,w14],[w12,w0,w13,w2,w3,w1,w9,w8],[w54,w0,w2,w3,w1,w4,w9,w5],[w0,w305,w2,w3,w1,w4,w5,w15],[w54,w0,w13,w2,w3,w1,w4,w5],[w54,w0,w2,w3,w1,w4,w5,w15],[w54,w0,w2,w3,w1,w4,w5],[w0,w7,w80,w3,w1,w4,w5,w15],[w0,w7,w2,w48,w1,w4,w5,w15],[w0,w7,w306,w2,w3,w1,w4,w5],[w115,w0,w2,w3,w1,w4,w14,w8],[w115,w0,w2,w3,w1,w4,w5,w15],[w0,w2,w3,w307,w1,w4,w9,w5],[w42,w16,w0,w2,w6,w3,w1,w4],[w38,w0,w2,w3,w1,w4,w14,w8],[w38,w0,w2,w3,w1,w4,w5,w15],[w16,w38,w0,w2,w3,w1,w4,w5],[w32,w0,w2,w3,w1,w9,w24,w5],[w0,w2,w6,w3,w1,w4,w14,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 51) (nx := s16_x_6) (decHints s16_P 759 [16190974054450991589,1288225091044974097,12732896733522983838,12330226943665429568,11212668238207955211,8867589132218553770,12733175552768994283,12817529305288738128,8907576769740255719,6596429522778602334,15815335171338242907,14680410128114219995,11169058064847059915,7521543543677736347,10683827953844250184,6937309543651492582,9097799444050501728,6225476911146690123,7585268204216640558,5063741446958638126,7740750337399266886,1977563040697137834,3254743169592552555,13626387973140700975,13039798299596251199,2207939498931668180,7053049553977567905,2189278796138275742,12734304281730376164,4220076515561345210,813510490529108218,12734690565272352314,3133117800514650118,12297620108084384289,13189166276327484065,13309403023206013624,13477973730168190389,11853337103615374347,1948716898128017499,13962555358221415967,9801671495991227923,14191377448769928118,15345272281873955343,2199086584301065,2308318884044438711,16946678224135880736,213868643829047296,12686905986025903792,2350225488626174094,12758517541423033323,17366615817795168010,4158621075727182768,7331215594842252187,6582967842980989750,13309178929714411227,13599097803638878395,2041367704921430955,10825329252816785216,10428432266715110075,13373117328952865919,13095827498262465427,13672283817921682869,12731882531359798453,4265913762625944283,4265870586621436683,830228829228053259,3712604443539672747,12325109160486809691,813510490529085952,7743412866160593818,484575873797]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w0,w2,w6,w3,w1,w66,w14],[w32,w0,w2,w3,w1,w4,w61,w5],[w29,w0,w2,w6,w3,w1,w4,w106],[w0,w2,w6,w3,w1,w4,w5,w107],[w108,w0,w2,w6,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w4,w109,w5],[w110,w0,w2,w6,w3,w1,w4,w5],[w32,w0,w2,w3,w1,w4,w5,w25],[w16,w0,w2,w6,w3,w1,w4,w25],[w16,w0,w2,w6,w3,w1,w9,w8],[w0,w2,w60,w3,w1,w9,w5],[w41,w0,w2,w3,w1,w4,w9,w5],[w16,w0,w2,w6,w3,w1,w4,w15],[w0,w2,w308,w3,w1,w4,w5,w15],[w41,w0,w2,w6,w3,w1,w4,w5],[w41,w0,w2,w3,w1,w4,w5,w15],[w41,w0,w2,w3,w1,w4,w5],[w0,w2,w6,w48,w1,w4,w5,w15],[w0,w2,w6,w111,w3,w1,w4,w5],[w93,w0,w2,w3,w1,w4,w14,w8],[w93,w0,w2,w3,w1,w4,w5,w15],[w0,w2,w34,w3,w1,w14,w8],[w0,w2,w3,w1,w171,w8],[w16,w0,w2,w3,w1,w18,w9,w8],[w16,w91,w0,w2,w3,w1,w9,w8],[w16,w0,w2,w3,w1,w18,w4,w15],[w16,w91,w0,w2,w3,w1,w4,w15],[w309,w0,w2,w3,w1,w4,w5,w15],[w0,w80,w2,w48,w3,w1,w4,w5],[w310,w0,w2,w3,w1,w4,w5,w15],[w311,w0,w2,w3,w1,w4,w5,w15],[w0,w2,w48,w3,w163,w1,w4,w5],[w0,w2,w3,w1,w4,w312],[w67,w0,w2,w20,w3,w1,w4,w30],[w0,w2,w20,w3,w1,w4,w30,w8],[w0,w2,w20,w3,w1,w4,w5,w79],[w0,w7,w2,w3,w1,w4,w313,w5],[w314,w0,w7,w2,w3,w1,w4,w5],[w315,w0,w7,w2,w3,w1,w4,w5],[w0,w7,w13,w6,w19,w4,w5],[w156,w0,w7,w13,w6,w4,w5],[w316,w0,w7,w13,w6,w4,w5],[w0,w7,w13,w6,w4,w5,w8],[w0,w7,w19,w39,w1,w4,w5],[w0,w172,w13,w2,w3,w1,w4,w5],[w0,w2,w3,w317,w1,w4,w5],[w0,w2,w94,w1,w24,w5],[w0,w116,w2,w3,w1,w24,w5],[w0,w2,w3,w1,w4,w318],[w0,w2,w3,w19,w1,w4,w117],[w0,w118,w3,w19,w39,w1,w4,w5],[w29,w0,w2,w3,w19,w1,w4,w25],[w0,w2,w3,w19,w1,w4,w5,w47],[w0,w2,w3,w19,w1,w4,w40],[w0,w2,w6,w3,w1,w4,w112,w5],[w113,w0,w2,w6,w3,w1,w4,w5],[w29,w0,w2,w6,w3,w1,w4,w8],[w0,w68,w3,w39,w1,w4,w5],[w68,w3,w39,w1,w4,w5],[w319,w0,w3,w1,w4,w5],[w38,w0,w173,w3,w1,w4,w5],[w0,w2,w3,w77,w1,w24,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 51) (nx := s16_x_6) (decHints s16_P 858 [1975702610275644587,10761681225014845035,17493875085902789296,10016264965828864896,3319101216955285744,2141664747825603568,2590619060219392180,15815387472344322891,7713324442637508417,13144677182281421583,461302970791596979,16941984414139921334,17418681165198093291,4540190340207808291,5701046798283168562,11940655164502569215,10077889984901909467,13477879208885304139,14065692646713850639,10761333768874817717,4666024126562872075,12725295702530006612,6147462332011993786,13455273261083743723,13973183841327377083,6101060188667625394,6101053320888822597,6875666844338465605,10044072487902698849,13094413020952487551,11966563082028847672,10077907726855035757,13098928087352742083,16695372814000001479,5901881417122127441,16192102820812294942,12705451407838944161,3984845619192318896,12973581571095894839,6503396029998016689,562966165581019577,2310006893226800896,1059167387061760032,2306378140134080637,7723119013469561344,14659225380983603230,7378996723864468663,13990070169895676843,567119330348638914,7745464771608996733,13599940377703135083,7714930057121591729,8139702557056381,13258738178474409992,13393963877594295054,2215401588829219590,11904992318100410385,4157837581315328595,8906740936128308666,845352549845015451,12818684976589749003,2178367838184428003,16407146835499422181,1241651359871482705,16509768653166967675,12818685428514283697,8456749730107872,3108240896894153185,12733558875591748386,3993464878025348784,13165060006052311903,8897738542878929776,1233840260698025473,12733558764876195761,1531060817846580912,13060451772974209463,135866515447750464,16289004181818075934,2442835424032005636,16167407395038814763,16149392722281651749,1576363411009300145,16212996227342236446,12682161524568471473,8897724481006539015,944896]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w320,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w119,w25],[w114,w0,w2,w6,w3,w1,w4,w5],[w321,w0,w2,w3,w1,w5],[w0,w2,w3,w1,w57,w47],[w31,w0,w2,w3,w1,w66],[w0,w2,w34,w1,w4,w40],[w0,w2,w6,w3,w1,w37,w8],[w174,w0,w2,w3,w1,w8],[w12,w0,w2,w34,w1,w8],[w175,w0,w2,w3,w1,w8],[w0,w2,w176,w3,w1,w8],[w0,w2,w3,w1,w18,w37,w8],[w91,w0,w2,w3,w1,w37,w8],[w0,w177,w2,w3,w1,w8],[w0,w2,w178,w3,w1,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 51) (nx := s16_x_6) (decHints s16_P 534 [8579618380455531,1288063007562457195,2196452674140797726,16190974054450991589,1288225091044974097,11210995688028404638,2298258835138879315,12722639389388529152,16149410197421294051,12818657541778985041,1969573133228397283,3339804731501793717,16509635368623924633,1289470107574803993,11390136850600327966,7206994933247073915,7928595947624334432,384223669389779179,14897540195032150169,6162478266407276993,16021998664107644165,13475049712698414560,4995756831887702869,6166868258245707237,6162478266407183765,6608282291304486219,7776342630226023769,6824836652761181163,7556587959310607966,7379551179070367366,5063811059267411465,6192661903280184320,540408865675313352,5071280498842537707,4927432537788531724,6936740110371162118,16955491578758649238,3342871710950746880,9674968281842468421,3334146649295111302,5047515685996545097,361798977266124358,16956269222403527685,5788653876701823461,10400377566279282773,888874894845981408]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := (s16_d_7_0 ++ (s16_d_7_1 ++ s16_d_7_2))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append s16_l_7_0 (LevelN_append s16_l_7_1 s16_l_7_2))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 142 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := [[w0,w2,w322,w3,w1,w4,w5],[w323,w0,w2,w3,w1,w4,w5],[w0,w2,w72,w6,w1,w4,w5],[w2,w11,w3,w19,w1,w4,w5],[w38,w0,w11,w3,w1,w4,w5],[w324,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w325,w5],[w0,w326,w2,w3,w1,w4,w5],[w327,w0,w2,w3,w1,w4,w5],[w0,w179,w2,w3,w1,w4,w5,w8],[w0,w2,w6,w3,w1,w4,w120,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelN true s16_T 8 s16_d_8_0 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 724 [11608504822283309536,11609834666032869857,12817696514501188017,1246115778950726119,1995458895901392699,13394193179114393777,11174013527014639079,12817766900689477041,4257222552586390293,13479573515230556433,16175535734375977440,16175523015416735409,1255147567700454933,484056385021740977,1662698144089442078,8554313747810662193,2403535135809516139,144680346181589777,6565599389612183810,8608597543955050769,16148519656557187457,3492268244235052721,11403338329295041338,16403018289102942515,8105555319611766705,8632053890063747019,5527266173001614819,16864478336252619294,2173864384740387415,16158400058908652000,723305891892010533,12727343012869348106,15783059348910017293,265777269342670256,16193537641240309835,17284848815261740725,3106958082341725872,3718631008547060510,11943240780391619387,12835975467968912298,15784601965426318888,4268077518208769579,1851466784088931259,7053399950211264859,11178597442531209822,1241608873218060955,16337670836615582897,6564472675985699055,2716333759906125233,8871442395432096411,7034100010916189361,801184092247690078,9671259465980601966,13021233544942732904,6970371239906589539,4256529647543192331,770228402180757793,18098647191017386353,3906422613205968427,16324011562144772319,1025422282860950131,88686280138037376,12836017749932485444,6855282564218456872,462737468166]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := [[w0,w2,w328,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w164,w8],[w0,w2,w3,w1,w4,w5,w165],[w166,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w329,w5],[w22,w0,w6,w3,w1,w4,w28,w5],[w0,w2,w6,w3,w180,w1,w4,w5],[w0,w2,w3,w180,w1,w4,w5],[w22,w0,w6,w3,w39,w1,w4,w5],[w22,w0,w2,w3,w1,w4,w24,w5],[w31,w22,w0,w2,w3,w1,w4,w5],[w22,w0,w2,w6,w3,w1,w4,w5,w8],[w330,w0,w2,w3,w1,w4,w5],[w12,w22,w0,w2,w3,w181,w1,w4,w5],[w22,w0,w2,w34,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelN true s16_T 8 s16_d_8_1 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 872 [2387780476268646882,7689443037290055198,2225441402453664427,2932541674839806226,12758991432888035882,7184286084210187819,1962239319291413675,13266227371196540446,13528217014791516336,12672004498977960369,7341065353648041416,12733003122692810014,12745662693427425460,7255503556290759584,11185642816773438366,13107264077073963835,13093012723130741219,15891793256970959283,13309176191275179579,4259854522014972691,4313106468608621435,800246119324650334,12733277834565061403,13308339967903899829,854289589735197456,5407595797842430843,7689521888538005051,13117766784469153451,7398124145678660064,16094453097198664507,2164933669391365168,809305626988753846,4259889705957079867,12948327882961402675,12275667593363594041,10025620495012898234,13668674173480907234,4268017296341639650,3027064616507030347,2462192764994060842,64651320226041986,2500098243931377904,7072533807636852768,2821292000617195903,12348876924068703010,2461425797512736875,7718616422384448043,13158222571258765854,6568980415835660981,12865427049788680626,3292935245541837613,13135702372487837323,16599753360315648875,7111749106912862241,9379346706454309247,12817854884526274560,6004461721887266,64094208180271025,6243038272028301829,16517430587167878742,384418240452213249,2186630063142440117,5864080729249109275,11893544110641093546,9823928540728086618,16999816527112130645,5036437602403804539,2653300782252029510,4979670707563513884,7329145953176110165,12869921808105190043,15809805931865344811,7184995559260515766,16337696820520792651,12330412549515423334,2692224319778711070,11963427191540855467,13816964152634185376,5789013754959837959,4491701106121587120,1969510703320041336,1797152432]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_2 : List (List Nat) := [[w22,w0,w2,w3,w1,w4,w81,w5],[w62,w22,w0,w2,w3,w1,w4,w5],[w12,w22,w0,w2,w3,w1,w4,w8],[w0,w2,w3,w1,w4,w331,w5],[w182,w0,w2,w3,w1,w4,w5,w8],[w95,w2,w3,w19,w1,w4,w5],[w0,w2,w3,w1,w4,w332,w5],[w333,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w334,w5],[w183,w0,w2,w3,w1,w4,w5,w8],[w0,w7,w2,w3,w1,w4,w335,w5],[w0,w2,w336,w3,w1,w4,w5],[w337,w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_2 : LevelN true s16_T 8 s16_d_8_2 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 877 [13334120231585535044,11797807300222817203,12989863780728673878,4919543070732819257,5527547337185657269,1591571299551380549,5357976966101842596,1521729890708867924,11041484404395032896,7280981689793841931,5886689066166739126,1953304910368102635,12362597560525799860,1966114856773530708,4907546184428676110,12446438304814233413,14671336478742596522,12820160077746858558,2173182681642050028,2219108098006281931,4304098994845629098,12701422297005361934,1025672048997171406,13493031593399596212,5349048974826904251,13744620798259487897,5603846032357485242,8920359737505361346,3703663873018738379,8609113884672602928,14684966379580757475,1714588863608251515,13106451055264601879,5528094564951768247,4266095990090711854,11185590841310919475,8863219375335027763,13419419826388217403,1418941406593828275,12951421839972438961,13238247231321281560,13669471036586555315,12890344724819639111,4187850346450707387,12932986912598504283,3797855977163961140,4748959912061448371,16192102820812294942,11173091592166624066,3331290206866325195,4995718198368515002,4256248068033289931,7983546582928404875,2178421480882097035,12948043420843357109,5768095451077559403,12734855157903503435,12948018028997198048,8319244283751414963,289614678475408387,8920359737305100657,9024285438847763659,8892052951791745259,13814487824462695419,14685107694523560163,14895169045810359482,16999781985803823968,16971683168107829425,11182098245582920683,12799512710301290187,4269954170458151445,14689558299761894459,10021375249093217243,1291613562318035889,4270455190908179377,13092168675776952759,8614111441657574832,8866421135375039243,18335474266016533259,8205756687559286795,4268055697779045566,3881739]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_3 : List (List Nat) := [[w33,w69,w2,w3,w1,w4,w5],[w33,w0,w2,w184,w1,w4,w5],[w0,w2,w185,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w338,w5],[w339,w0,w2,w3,w1,w4,w5],[w33,w0,w13,w2,w3,w1,w4,w5],[w33,w0,w2,w3,w1,w4,w8],[w33,w96,w0,w2,w3,w1,w4],[w340,w0,w2,w3,w1,w4,w5],[w56,w17,w0,w2,w1,w4,w5],[w17,w0,w2,w3,w1,w4,w341,w5],[w12,w17,w0,w13,w2,w1,w4,w5],[w17,w0,w13,w2,w3,w1,w4,w5,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_3 : LevelN true s16_T 8 s16_d_8_3 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 795 [3996766759904982903,105574245205243694,1663823952888325150,6788171532385851159,3977214337826125739,3978709506094217015,8610339194401370593,11174366749516673508,4013605788352885043,6564580586457609269,8863219375819567521,1230383496061760436,12811360715539001739,1995394849308773148,12759070346629446446,12949053673379967927,4846791373992734790,12914550988709508019,16145405972800813491,11796532411187807153,1225261950975630139,4256336208650244411,8879764636037067147,12733043095000308539,12948887631696180032,4187842649979057076,4445953414818804571,18316336719147283419,2164857285136998658,136147992366528993,3473104203743404860,556962813493095072,7712414944774328027,1227080523348391735,12324957635459984299,795762790675557120,792880615488794804,5425480802136484654,5425554080385420043,4991217649190965220,812088576092015428,16432301198256759838,796762510010790067,12973538677475248964,13018581287672670900,12342876376417349856,12324857578817014452,2730340305422994096,2534878269823703838,3797479231372080563,3688645711440851771,16289642871306838715,11180671759019819538,16292302283111772834,1707675295208890898,12736709784203616513,712165136491663295,7676563831230720798,64094414136588210,8463173233165947784,2565707863647478245,12865414495606615218,14658284746212840744,2002724881986966818,1860552666972363723,13191631715566617106,2678148514599514113,1005428762884121892,3521533551395648611,12980821445505231879,518]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_4 : List (List Nat) := [[w342,w0,w2,w3,w1,w4,w5],[w186,w17,w0,w2,w1,w4,w5],[w17,w0,w2,w3,w1,w4,w121],[w122,w17,w0,w2,w3,w1,w5],[w343,w0,w2,w3,w1,w4,w5],[w17,w0,w2,w3,w344,w1,w4,w5],[w345,w0,w2,w3,w1,w4,w5],[w17,w0,w123,w2,w1,w4,w5],[w12,w17,w69,w2,w1,w4,w5],[w17,w0,w2,w1,w4,w81,w5],[w62,w17,w0,w2,w1,w4,w5],[w12,w17,w0,w2,w1,w4,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_4 : LevelN true s16_T 8 s16_d_8_4 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 734 [3617131963090117090,4266232088924248883,2716641939523154739,5382333765549417342,13383486614144727732,3004713057490475817,3039411545825223070,1996186634968701474,5383115791914941201,5382334397509448875,2894158879301221044,12982543692830485032,4662514565721115502,7234015625925006347,2607060855336231982,4921137400134263878,5063812768011142326,3037722110021252678,13456390834525324326,7125366286404230731,2594915794725594212,6572356739107865771,8880451794282558371,809437693723948211,432874450765722419,3320347092364997350,5092239306584887572,3124191006955320420,8895457471900398438,4289599136873514935,4156928428833093691,10022311044647904155,7358406839429597964,12818840298822771403,3720918003343287046,3797514415744168753,12930806202991063867,12890997588534427195,4948158870059395946,11173749691372553899,12779828824887106395,13481544279825506597,2385132166844231953,3077835611095458406,12793356623225426449,5071724305069531672,1489394356459973476,8579661296909619687,1663823982255191831,8619405289488586519,4702110988537815108,4702167129179373889,16437578870829652926,16437668342390857297,10454133779439292689,12889754140618627995,16491640949816196633,5455068269279190541,12990829818886415662,18323304408449875528,424562002569060352]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_5 : List (List Nat) := [[w12,w96,w17,w0,w2,w1,w4],[w346,w0,w2,w3,w1,w4,w5],[w187,w17,w0,w2,w1,w4,w5],[w347,w0,w2,w3,w1,w4,w5],[w62,w64,w0,w2,w3,w1,w4,w5],[w12,w64,w0,w2,w3,w1,w4,w8],[w169,w0,w2,w3,w1,w4,w5],[w92,w17,w0,w2,w1,w4,w5],[w17,w0,w2,w3,w1,w57,w8],[w348,w0,w2,w3,w1,w4,w5],[w17,w0,w2,w188,w1,w4,w5],[w7,w2,w20,w3,w1,w4,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_5 : LevelN true s16_T 8 s16_d_8_5 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 815 [5385103090627396692,2180557695077428036,5383049136535467179,12340684000189983582,12342871977326496436,6572356739098626740,8880451794282558371,8348324278524654771,12322377458434028403,16473625286230624944,1489359189526727345,11176722179959667633,12793369832025862881,12961670965348274456,13524610651247417623,16912330838030107370,4821864998839036673,5383002958718085918,3545356943809028579,12919477903124443979,3688645711440894781,6791956132776633275,3584373895825802209,11183366673011559251,15815309469630044979,13969110642951814107,795898238842782016,815349492399550025,7234002470195061476,886577670639613047,12734373541891560452,5148832930467079312,3869614501678892356,4446138270060094299,4301864769590440827,6925991074812606263,4929719115581173344,12998466339834448566,5411551709145796938,10022963150312053169,13177885528266682641,16625901260004593940,6944739100161623618,4948158869197466414,7198066424487888555,4922351123607603304,5432417453496551147,7224871751556248724,5063812228051256838,7225568644982399072,16459200892770574436,4187842859232412771,4445953414818804571,5418731621810942939,1166400740700665011,3362863686586380318,12341177025394983905,1225789718335186091,18091411721370188699,13524610651331474145,5382111277979734506,2166770957430731947,16226094844809513648,12330364895457632579,11177506229644405572,52618258440761446,4661494351409080902,12152954844016764790,3110686715278297736,2265277235063]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_6 : List (List Nat) := [[w2,w20,w3,w1,w4,w9,w5],[w0,w36,w2,w3,w1,w4,w9,w5],[w56,w0,w2,w3,w1,w4,w9,w5],[w0,w7,w2,w3,w1,w4,w14,w30],[w0,w2,w3,w1,w4,w14,w30],[w0,w7,w2,w3,w1,w4,w9,w97,w5],[w0,w7,w2,w3,w1,w4,w97,w5],[w0,w2,w3,w1,w4,w97,w5],[w55,w0,w13,w2,w3,w1,w4,w5],[w55,w0,w2,w3,w1,w4,w5],[w0,w7,w2,w3,w1,w4,w9,w5,w30],[w0,w7,w13,w3,w1,w4,w9,w5],[w0,w7,w2,w6,w1,w4,w9,w5],[w0,w7,w2,w46,w1,w4,w5],[w0,w7,w2,w3,w105,w1,w4,w5],[w33,w0,w13,w2,w3,w1,w4,w5,w14],[w12,w0,w13,w2,w3,w1,w4,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_6 : LevelN true s16_T 8 s16_d_8_6 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 948 [3346093560443205427,5636100333692924835,11760223238812197707,1401875609308509363,4928986672201716467,7455460979958264630,12899324405866579524,5470569564314245897,3677868917314872240,763647474604051002,15000218410567147786,13623319563582447096,9226952651125766582,3609094913430698103,221369365312274,1157055711447746367,12877955225629040834,11670709870155203255,2264082518119987791,8554335821792459447,7812457185658235755,11581582219645048171,1975702667449277355,12761707573318392684,8553197468921279162,12347381074938800042,796604260500069045,18310240854478818203,1202994829306129156,2184775443246288395,7929478895347895051,12734414596439466165,16588555886702672304,2162681555989690241,2189791442309722214,13094410510274020692,13094415685641766328,15559985001619229544,16364938606291914367,16408578707171967071,5063650766530775857,12923978409913154310,4259916562719542069,2183598429647123230,3727629965273543603,15798265377860563123,13093571612007684955,1985169035764685677,16964692448211669727,16997427992261880588,17352007536456289359,7617358715676223072,10043429273997784795,13176245764787103926,13503118361373330277,16938880887063011510,3390301162743467020,17869930927579095235,12593572054712024934,17392657209946726309,18116685042766633077,13224970112220269819,12739764977544973180,9803341386524637839,468351274892175372,895849509919875307,646336377162296107,506373600190583224,1065955407135536896,9217469860586463232,1159131578226450438,1799032739525998176,17379802940106274480,7428431843251263442,12760799355177756519,16229651537233795861,16257554533857498551,16623320716517908146,9744861379900651105,8050883238485059207,13596622046697558751,14295644877310617532,1612515949215595104,13180887718419335958,3199274696264152974,3227722177287500742,13452452985982890207,4354617022968673082,3184874254286419040,139259]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_7 : List (List Nat) := [[w0,w7,w2,w3,w1,w4,w14,w8],[w0,w7,w2,w3,w1,w4,w9,w5,w15],[w0,w7,w2,w3,w1,w4,w5,w15],[w16,w0,w7,w2,w3,w1,w4,w5],[w115,w0,w2,w3,w1,w4,w5,w14],[w0,w82,w2,w6,w3,w1,w4,w9,w5],[w33,w0,w349,w2,w3,w1,w4,w5],[w0,w82,w2,w3,w1,w9,w5,w8],[w0,w82,w2,w3,w1,w4,w5,w15],[w0,w2,w3,w1,w4,w350,w5],[w124,w0,w2,w6,w3,w1,w4,w5,w14],[w42,w0,w2,w6,w3,w1,w4,w9,w5],[w42,w16,w0,w2,w3,w1,w4],[w38,w0,w2,w3,w1,w4,w9,w5],[w0,w2,w6,w3,w1,w4,w14,w25],[w0,w2,w3,w1,w4,w14,w25],[w189,w0,w2,w6,w3,w1,w9,w5],[w0,w2,w351,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w4,w9,w61,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_7 : LevelN true s16_T 8 s16_d_8_7 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 918 [17739473748576771910,1953625981698382690,2159998245420928782,16194340325861709080,1124935496291134960,12808714226008907955,8283069177621332977,3314309233233652587,12806751396328893306,3704557780079183985,7387550538360097110,3414693021632342896,13904408384511853398,13074477007144705116,13550781306477920483,18030780481027570329,14330786054236258605,11942124520651710913,1170689359903177819,13741255113761665419,11579238984196995762,13450669572085206890,12876554501899789749,7368468668095166350,6655424106040419894,10825338209648640735,7219096232491944857,11183453162917928806,14684949395027374515,12804221338513660204,16911493455813326629,2426057798610234277,2950621653353278241,16930735976807902123,3701223554557280262,4229902259749321395,8318345750663408427,12955378086646846691,9994016126586366794,2178447443883243595,16097490460443286632,13373833081187238066,6069559857135522739,4278951493475058614,17734159261762816059,4268165269301872200,11795967233133054873,4263557266851104936,3106967703817251507,13347432543514475294,13756996486574619059,2489274679741360805,1021151006745831602,4274447912208837595,7735841703608408891,13164589337434340019,6536143605574840752,6729581282040656555,13092163887249239915,806341193315846960,6561194345433708953,16843007311882181387,1006465468923993697,43685363790098276,4268088052910098635,6441847562080774731,1059155436189896853,3133145773603097098,10806738509786726896,7741941426728858987,6247267730144552631,2157517862811145413,4674503779451366329,13974678129262114490,12733096570937349995,16622980536207456688,3317778908203889345,2185027244663103664,12818702539439517963,816243037032200112,12731880315257140590,12974290237725806777,19780217826309312,1446805701465768064,55184482970389654,11173965499522054929,2196382317501158577,2167834102225049062,12889687408041163542,12761426301010660119,13394192448745487124,3477817291116537319,136249270094228031]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_8 : List (List Nat) := [[w0,w2,w6,w3,w1,w4,w61,w5],[w0,w2,w3,w1,w4,w61,w5],[w32,w0,w2,w6,w3,w1,w4,w9,w5],[w32,w0,w2,w6,w3,w1,w4,w5],[w32,w0,w2,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w4,w9,w5,w25],[w0,w2,w6,w3,w1,w4,w14,w8],[w49,w0,w2,w6,w3,w1,w9,w5],[w0,w2,w6,w3,w1,w4,w9,w5,w15],[w0,w2,w6,w3,w1,w4,w5,w15],[w16,w0,w2,w6,w3,w1,w4,w9,w5],[w16,w0,w2,w6,w3,w1,w4,w5],[w69,w2,w3,w1,w4,w5,w14],[w0,w2,w34,w3,w1,w4,w9,w5],[w12,w0,w2,w184,w1,w4,w5],[w93,w0,w2,w3,w1,w4,w5,w14],[w33,w0,w2,w3,w352,w1,w4,w5],[w0,w2,w46,w3,w1,w9,w5,w8],[w0,w2,w46,w3,w1,w4,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_8 : LevelN true s16_T 8 s16_d_8_8 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 977 [5670559834548745525,12701651139368860475,10077802363899612670,3416922533789424523,16941979260051732472,4194456141133713072,3594926590896759899,4259922234853340123,16490836805675430686,12912870379549309745,11814748591166307120,4548638303837228528,13670885269954212618,13564591349016500413,5622187783504322406,12692252207712569067,13135708968577142270,13161307453451049828,15810087545355012973,7617446676605398454,16625988784360240715,54076656277258607,2193181274300081676,5827540279453095109,9436938149277384449,7731620581130812479,16425111691038148459,7562690425177464603,7718075044412287851,12685244528955143577,10718814211730485424,7740311567957606857,17295160588504935424,339863953417661259,4975897066242537712,7928595940152468672,6127538972642402539,13741010623803726085,3486690544485578430,5827600654914070003,2025553539766547654,3314584658187873295,13962783648696311633,4546677443250568081,2159123297457418015,1280658117323374561,17850227991776010063,14825040575909821323,13187775994327243764,13110857666680755126,1203024217972720927,1243200476112772929,8105313690092878001,9587586789959606023,3598692114678746956,14249441226762097375,13636786676382679493,6643361138007654624,8605876904530824220,4006967231483426715,4371654570433813299,12818121999893836971,3966387829307042678,16365530320519509809,12942069285207072945,12718306339942806841,5425561341097870259,2070727529144765387,4317554930982378443,14390047223739298107,3537361263033115568,1853103117776590641,8842724540680342291,12356390474786896817,6821579117722041015,10049625444461911563,11183453460279018836,6428733499932089259,8556202338614229909,13540842748415275403,8867212830297494214,2160244293794233339,4229912711383396402,13599942496237564843,12334857138965066807,813661330089275710,7371095950839647095,7523372816150193078,6657362270164302694,7378190743087361526,13138234743151344537,7366546925762667443,4279461670489929531,7148957870273565587,13372229329437455964,8318495112329334960,15256506525758220]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_9 : List (List Nat) := [[w93,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w353,w5],[w354,w0,w2,w3,w1,w4,w5],[w0,w2,w46,w3,w1,w5,w8],[w49,w0,w2,w46,w3,w1,w5],[w0,w355,w2,w3,w1,w4,w9,w5],[w0,w2,w185,w3,w1,w4,w9,w5],[w0,w190,w2,w3,w1,w4,w5,w14],[w0,w2,w34,w3,w1,w4,w5,w14],[w0,w2,w3,w1,w4,w356,w5],[w0,w2,w3,w1,w4,w171,w5],[w12,w0,w2,w3,w1,w9,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_9 : LevelN true s16_T 8 s16_d_8_9 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 855 [1563208233086294449,12793346315801174363,2139573834694609687,14389529806273976087,1291038491860777648,553954507261811377,13105891828440936619,773132281441188615,4731950677225417472,13347432543508149419,75067089090754995,4297483746929193131,1157964645336234843,1779960975874830608,8876097521573213107,6173268762758470459,12746234448852357547,12775327521010398128,15798093223334451737,1851431435005271473,6994478425784914251,2164927820363336542,7256678259908045281,17610310824763876534,7368931011373479181,13144712845234046568,4279461658324526182,13503529372513383950,10681196459812349371,12949045562487539376,4878441037423883331,5433112731851997158,16946593354238823910,4923914201072036790,4482121645283718229,5461682497853458288,13289485585909233802,3691327971030287509,12910522137309506106,11184186526457867058,578714627578149299,13597693798819836672,15837819295740925116,1419687973163207536,12914929771665949667,6221223378824737859,1986564320577153838,13455360456711195595,3218855387237397930,3133138787459814700,11197702960422660987,12805617988734892467,11294106025765176662,1384041811135892411,1289485709264775987,12390915192408206101,26990077994579285,12944222993008049182,13812816042690034229,5238736643769971171,12912905588876131102,3725636031361523277,2299856939535348667,13527328642425338288,13094984111673290474,12994365759889261034,16913473672839932698,13456116547042170177,13671438299372042932,13811232440355304634,13383213454348970683,11049678809222896570,6144394639427186265,4993253475924848118,498005397602583877,13060918654252752670,6144042367498329745,11219286174159623145,48025]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_10 : List (List Nat) := [[w16,w0,w2,w3,w1,w9,w8],[w0,w80,w2,w3,w1,w4,w9,w5],[w0,w2,w48,w3,w1,w4,w9,w5],[w16,w0,w2,w3,w1,w4,w15],[w0,w80,w2,w3,w1,w4,w5,w15],[w0,w2,w48,w3,w1,w4,w5,w15],[w0,w2,w48,w3,w1,w4,w5],[w0,w2,w357,w3,w1,w4,w5],[w358,w0,w2,w3,w1,w4,w5],[w359,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w360,w1,w4,w5],[w125,w0,w2,w3,w1,w24,w5],[w0,w2,w20,w3,w1,w4,w78,w5],[w0,w7,w2,w20,w3,w1,w4,w97,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_10 : LevelN true s16_T 8 s16_d_8_10 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 869 [4496959017720564633,11066674399742799460,7125739036732941899,4818822986330403305,4279459685724808115,4265816612511672606,13744067690018309091,13378386383168844724,13140771267844356203,3631140052571235251,7365139333838482274,12912833579053353779,3675834499578469939,1491733490465291440,7392860049308750711,12988449706504616713,3509223555713708863,11088877469407687145,5904750601313838670,16365682210366028431,16398612543656107665,12767139515917447667,11041484427981970524,16122027903170448139,3688642380677500690,13205362399615347258,4122536087333317426,4568975349309709881,6697964459185799104,835764333014343516,12952298993885497611,12911907114392268979,10636116193562014655,4851312694383950257,11626915532081738675,4268077502462563761,2139510209591839556,10020812299139789275,18099431101222820017,12948993592015272721,12948046515450983491,2167104094527492586,16912207628145964203,12690604652637133329,4472895437467331338,3547456282038219227,4473395430675912881,12991394241594057019,1376326029244873402,16258376278516800275,2169485129365002162,11177389678006455115,1577700758597526939,6808209078576118558,1880729144247653349,1779285920446787931,12815869811918942603,361901027042114324,2167891113447764449,16214454017172635771,6318850799842695090,390499712816885883,713035057242683365,5899815955398501662,2164179574642301806,13081652578278225637,5815760487783414617,136531012927337739,6320051640218243413,208743636447986942,4274444010928715102,6141571046067922235,1062615501338747829,18154858317203114927,16873768044464746175,16085600035763921539,8303292492668976817,3128688285455719227,58452504172720610,9153109054821535659,29069]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_11 : List (List Nat) := [[w67,w0,w7,w2,w20,w3,w1,w4,w5],[w67,w0,w7,w2,w3,w1,w4,w5],[w0,w7,w2,w20,w3,w1,w4,w5,w8],[w0,w2,w191,w192,w3,w1,w4,w5],[w0,w2,w191,w3,w1,w4,w5],[w67,w0,w2,w3,w1,w4,w5],[w12,w0,w2,w192,w3,w1,w4,w5],[w0,w2,w68,w3,w1,w4,w5],[w2,w68,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w361,w5],[w0,w2,w3,w1,w4,w117],[w0,w36,w2,w3,w1,w4,w5,w8],[w362,w0,w2,w3,w1,w4,w5],[w12,w56,w0,w2,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_11 : LevelN true s16_T 8 s16_d_8_11 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 754 [12358426493832362663,12806726296458445263,13454986621619384752,13310584112648268721,500690720381910705,5827440986190201080,14318850570569443005,13164268786225009990,7740399868063755082,7895368145717455724,5388832113095135079,501324165397974655,12444232619920597164,13460032455428551650,8920447216675143212,3616921200974586950,3324574906099956528,3810786534683222683,11688024331752813324,1230114791212329394,1241608874777751963,16337670836615582897,12732490246542065737,11172200020017035833,13380389865511426827,13668626838592731568,12948047599779233200,4229912711446705072,12946506097152930731,7758412650051210042,13018581296790613931,2181649557827477690,14654162610000502283,4729389613468889908,12874450221503951681,14158796353739472055,1047968838218559042,13495393151031030052,2461986513864625083,3693899659730283076,13450619600811275075,12869917940746267305,12878521120048984617,4301864754490854194,16455638046796352307,4846403927656300193,11665552476226143043,3331348372848239134,5997558007347131317,16887278856357014046,3106965538481098273,12258283455584656270,13524560047760954298,12817841212252795107,16347685164252287458,7206996401808859833,10190380354265543760,13741292687447350287,795928447301860100,11795966023071150094,1360263704584194619,8875323741721788946,1851261381499805739,2716333777085993747,12815869812187206363,1865135732401720085,12818666200009586149,13486640115117872864,3322005239477910545,13538406391010562427,14969880232205168171,7718617678137204226,253982]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_12 : List (List Nat) := [[w56,w0,w2,w3,w1,w4,w5,w8],[w0,w7,w2,w3,w1,w4,w30,w8],[w0,w7,w2,w3,w1,w4,w5,w79],[w363,w0,w2,w3,w1,w4,w5],[w0,w2,w364,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w30,w8],[w0,w2,w3,w1,w4,w5,w79],[w365,w0,w2,w3,w1,w4,w5],[w0,w366,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w367,w5],[w0,w7,w13,w6,w4,w5],[w0,w7,w13,w3,w1,w4,w5,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_12 : LevelN true s16_T 8 s16_d_8_12 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 838 [576680654771610694,13476093569336560459,12869347855880424379,913950115118690595,16101488105776135695,2165862027979788112,1158001390061531243,3133145776996953090,366749801821680096,16262758621456957791,17005685995299994368,14558906941309655835,9803804204135985594,18086764516794702619,1975822430197508971,8498394267585645083,5989215006593069296,12683178548313174752,12752819796719349936,13092492960480146872,7710935186924942776,3720918003343287040,15797980099838163123,13491011674170931123,3329213335352848563,7233823022369497184,13123003584417488996,2572791493343601587,5900333003918913822,3036241141363029483,12759016526035722843,11721218961246903069,3148316353915620130,6155017386022805870,5900194556782294379,16004476825840257982,1130471795294149563,9345453128383116795,6828876576289000219,795777304648944414,5407428194528332587,13021236979279006475,5972821925281112240,11185590972181720587,2178352097045381947,10032712906195017227,4281581820231834427,12949453880133946142,16190972517802161080,12950016880872502193,3511031670322357181,818260542235915019,12734122223610760027,12735529624263569592,13419499511134793917,6031792895800095920,816193549031825589,16191940066502893598,12948890031803284305,3738748425771135920,13446528729688716318,12804467293951830697,5418589829497467106,807052200453059379,13453908749842295219,12818003074185081008,13381235986436674275,12296444271190390067,1957009869510928987,1021151006745831602,12732208012410629083,2644651679977616307,14945177781709369438,10025693767468542723,15806265298349362139,10027464371721678258,17323947756948956594,4547302981341982740,13893517305574588120,10354022726083068097,9808291313584053243,16933756754514200588,2314852092766519631,9421164002818503368,36536064798]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_13 : List (List Nat) := [[w0,w7,w2,w6,w19,w1,w4,w5],[w0,w7,w6,w39,w1,w4,w5],[w0,w7,w2,w6,w1,w4,w5,w8],[w0,w368,w2,w3,w1,w4,w5],[w62,w0,w13,w2,w3,w1,w4,w5],[w12,w0,w13,w2,w3,w1,w4,w8],[w0,w369,w2,w3,w1,w4,w5],[w0,w2,w370,w3,w1,w4,w5],[w0,w2,w371,w3,w1,w4,w5],[w0,w2,w193,w6,w3,w1,w4,w5],[w372,w0,w2,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w4,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_13 : LevelN true s16_T 8 s16_d_8_13 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 779 [8641258768674783249,1219544290281188529,10370382704945221392,8266552189428592653,1309187541285593227,16149392721664136433,13092723171354863281,12838402590776623794,6779010539016301346,16180063618781982763,12925051169772266165,9259402349451226998,577026167665504384,9046644586623104,16963910806923239659,7712046988286176235,3947887498823953408,3326870449235369515,14323345352815457999,13092726845926979254,13312280617924606130,13669196394373756342,12949752968302738354,13669196394373756094,13164240171897633714,13098375059338290878,2067349170338318014,6605267794370019498,2178947365210715,54325495344743787,13372229325744570396,12699025052530675888,1983836391957335040,6377704586900058139,13842671082902963284,6128433385323895808,13898584060528793861,12880484197080293808,13092979059206066609,7161254141748253154,12877395220172596067,3142152589558788789,5409126279638297499,5756369642902461361,3810803837689355792,13308899836438453809,4459326360257738162,12745949678419948379,12912747237720240824,13525166420596575027,6785705366321893858,5414649031570404934,7161677019723475378,12872021290262946659,12815869810946862633,13480594864335833879,12978927598650331313,445915866155337398,9976161469628883510,6945398423529054858,13672280523681768211,2501385400290932482,12835986098707843874,12872021191205433634,1491006086011050789,1229677703019434299,2191878637093249627,16167407533054529506,12817878271590932001,11681295423265178082,2171491896214594178,49698247782237360,6785655951058964491,480]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_14 : List (List Nat) := [[w122,w0,w2,w6,w3,w1,w5],[w0,w2,w3,w154,w1,w4,w5],[w373,w0,w2,w3,w1,w4,w5],[w194,w0,w2,w6,w3,w1,w4,w5],[w0,w2,w3,w19,w1,w4,w28,w5],[w0,w2,w3,w1,w4,w374,w25],[w0,w2,w375,w3,w1,w4,w5],[w167,w0,w2,w3,w1,w4,w5],[w0,w2,w6,w94,w1,w4,w5],[w0,w2,w94,w3,w195,w1,w4,w5],[w0,w2,w3,w195,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_14 : LevelN true s16_T 8 s16_d_8_14 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 764 [21110643387933152,432875657712808418,2191878814183982596,2171507850409575074,3111472427480845232,218899975246099426,14179216052959522971,2716412037693318836,4479026483770350574,10028868599574749739,12734778625064895920,12762644865384188672,6564473211511331641,12815855938780730801,1490991897084263197,3680394626086281627,1397069587935355697,7055647370282395166,243303315013042238,15842391460313895267,3906309857442146171,12722304873061003264,16934015436482165587,4901046984702429135,4925712836668640948,12858182804951483456,10305444565100470962,1960250792344247102,16430481073109670724,135307198178852435,16193267552048244062,12757323706457066400,6044025360930840048,12733895919011564318,11580283011800807344,12762639543466768907,137273894416093977,6564583259502439198,1707675002601976289,1995458649000644939,26594566810439947,11572846979041058923,12721276624693822896,10019859200759356168,795923595498489008,12817403912323268784,12749655491359932910,16240509258865443302,6562341052446011058,2315440311619443474,6618902777672368642,4256203063755649499,12816078224303726479,2191878637066788381,1238830819414403840,6567851439423611233,7012662208334881041,2748799251855880529,10286150899677093809,16358958088788130619,12937488256663020307,12891267398190205749,12941996998624979818,4702918760163679029,12960013597500589078,12937491199308804925,5383565633924051771,735618296500]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_15 : List (List Nat) := [[w376,w0,w2,w3,w1,w4,w5],[w0,w377,w2,w3,w1,w4,w5],[w42,w0,w2,w3,w19,w1,w4,w5],[w0,w378,w2,w3,w1,w4,w5],[w0,w116,w2,w6,w3,w1,w4,w5],[w0,w2,w379,w3,w1,w4,w5],[w0,w380,w2,w3,w1,w4,w5],[w381,w0,w2,w3,w1,w4,w5],[w0,w123,w2,w6,w1,w4,w5],[w0,w2,w3,w382,w1,w4,w5],[w98,w0,w2,w3,w1,w24,w5],[w0,w36,w2,w3,w19,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_15 : LevelN true s16_T 8 s16_d_8_15 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 874 [6565599111374117297,12793343020218652081,1490991897084255000,869509247214363099,7718615267089559825,16239425758969323806,7744792438759102386,16335086288273173371,13446113182342651441,2489127964602178473,12910460977121267243,4051466818931596089,13140988721088863032,4933529784475168947,13419067940096579441,136370003950377793,11941943898068484580,12876392433231070299,810854347788535842,6573480136492038923,3906369319783708214,1563130711579702838,8871442395432170395,1995458683627836593,1866203414161068299,7379911471065589406,1253971502339154400,12793472080521749251,136993063518977463,11479758924702658651,16934015436418494544,5612353625447729359,438453949221276467,3939359615677588417,12932989800444179291,12914972657852865341,18094253338424228660,7225650754920652721,11174745022583751851,16695372812656423217,6563347337520553473,14932548003694829985,1202773023771008537,6773950065724341022,1376326041083558369,15786719073715460883,12779835518415647201,800428294967253780,13891267156077424913,554471749905680304,16213266190563149744,7744792438754055858,152577031358409595,12817278534449107232,13092272744820318694,15842274899081764285,1322670780361612721,144680345678127707,12889789320551469602,218913727673212427,136992414830899355,15829595996416576046,12721452924788213936,73095855282903821,16193537641240309835,5764782367361328817,2163907603992123,361701302282150011,3338209342730974469,4469066210108745440,12698808446913362747,3979780653827142998,1709030163539760945,1609489246745129232,2216297687406403451,739735011941487681,16150667691860044554,124593]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_16 : List (List Nat) := [[w0,w2,w3,w19,w39,w1,w4,w5],[w38,w0,w2,w3,w19,w1,w4,w5],[w126,w0,w2,w3,w19,w1,w4,w5],[w0,w118,w2,w6,w3,w19,w1,w4,w5],[w383,w0,w2,w6,w3,w19,w1,w4,w5],[w0,w2,w3,w19,w1,w4,w24,w5],[w31,w0,w2,w3,w19,w1,w4,w5],[w0,w2,w6,w3,w19,w1,w4,w61,w5],[w29,w0,w2,w6,w3,w19,w1,w4,w5],[w29,w0,w2,w6,w3,w1,w4,w5],[w0,w2,w6,w3,w19,w1,w4,w5,w8],[w0,w118,w2,w3,w19,w1,w4,w5],[w101,w0,w2,w3,w19,w1,w4,w5],[w29,w0,w2,w3,w1,w4,w5],[w0,w2,w68,w6,w3,w1,w4,w5],[w2,w68,w6,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w4,w117],[w384,w0,w2,w6,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_16 : LevelN true s16_T 8 s16_d_8_16 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 921 [248666038853956064,428423421316544435,16103466085258044850,12739314119576585810,33229434778012540,11689574106933180199,7740310621272584882,4899995331996381211,14632607519928174256,737001753353571191,7711358849981921143,1259735889897004548,3133233205864965626,16623314139232740018,16073646236889216785,1635159614328199264,2716235155116003332,16103484869068225371,13258740424897533024,1689184142160737969,17304510724107601392,1153589191366606999,3965148308593933086,16134995678205063223,6320744338444782176,12948079685387945909,259866769604675331,8986787351453068107,3707592169694958027,1926239776811257879,12773353328603042171,8876033545451999238,16695156496030969360,1883122886006017,10308001633099707651,5642820578941825285,175947611675451615,1484904435377310496,8924968408306987451,6005192551520213488,4995667083027418611,17493868018275497652,7207646644289660429,508330697267627700,9435538677139578352,2177216861404514607,105574229976756272,11759846714108261811,4767952056254378147,3706994068597982019,6793600287764387697,3868661019287159603,4050493867127157595,12818259436430891908,818260242962889136,12757460843605201082,13236283473522636720,3796732057383646384,3761688987579986995,3179096253945547572,2164895178667273323,4746989600804387947,3544633340314127134,135866523821068685,6264835227678305054,13226358733282355754,13669184131427578169,1306654251537007293,4477336839755863056,359771380694061610,2173864381225447697,1230012848129094112,16303331277603606800,2171263190430524082,16335085887452016913,16330653278489222657,76931802603892831,2500309692619731217,1491006099663235966,2162258549744421648,3106957171641881058,16321786681493449502,2959171382058820286,2073192180526]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_17 : List (List Nat) := [[w0,w36,w3,w39,w1,w4,w5],[w385,w0,w2,w6,w3,w1,w4,w5],[w38,w126,w0,w3,w1,w4,w5],[w0,w386,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w387,w5],[w38,w0,w2,w3,w1,w4,w5,w8],[w0,w173,w2,w6,w3,w1,w4,w5],[w0,w2,w6,w3,w77,w1,w4,w5],[w0,w2,w196,w3,w1,w24,w5],[w31,w0,w2,w3,w1,w4,w25],[w0,w2,w6,w3,w1,w4,w5,w47],[w388,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w57,w4,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_17 : LevelN true s16_T 8 s16_d_8_17 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 743 [12817348042288361250,11457969022257988066,22485200393122339,8590354003615689566,10055354461605474854,136992416421754827,409927636150846304,121714955795360590,2566790241296900075,2500079531194385150,12817277710034657566,7971899510485819878,12230275059618591202,14639146899587902107,12930606055518549803,12912870391621038900,16455638046833556272,4259889706103888545,16515748439955053358,16293642723013684897,13034175858118633656,4299426789495726781,12731926541889680670,10281867482973367219,13495963175537888008,4254101454115102896,603442808730401339,16087413394029067839,3317475268442980976,12877971351581761825,76568548446438071,8626558306739228944,11689575962757961472,16153776011380230955,7417716320551167665,9297816743927546203,1400865203783035675,8871549289953824769,144537956393877627,7436312935482292994,5409312366774432155,8870034677085681995,557810525511381215,2003839248518000759,77096320285702990,1576395117691995361,1635617322365451054,6808209076625832721,16213769346764270336,1689095579929873907,1289607340149568846,2166759950399732510,8907576769740349051,3166122275677014878,16170728078919320048,267594805035409449,7713270884414274363,12961508221749596608,10082270848007125181,30125183559502811,4374019275245199843,15797980377797669771,13491011191383372659,3329213335352848563,12978814355397887456,4878493764420518835,6188034607810602299,1521659269088170030,6159610421280919893,6128848584087692667,807534887760635125,242955]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_18 : List (List Nat) := [[w49,w0,w2,w3,w1,w4,w25],[w0,w2,w3,w1,w4,w5,w47],[w389,w0,w2,w3,w1,w4,w5],[w0,w197,w2,w6,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w4,w40],[w0,w2,w6,w3,w1,w119,w5],[w31,w390,w0,w2,w3,w1,w4],[w0,w197,w2,w3,w1,w4,w5],[w31,w0,w2,w198,w1,w4,w5],[w31,w0,w2,w3,w1,w127,w5],[w0,w2,w3,w1,w4,w127,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_18 : LevelN true s16_T 8 s16_d_8_18 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 779 [12762650501002365707,827270399024369888,14924378563369022731,3338821118403346012,16190973945514680496,795794965541048401,3317836688518351675,232950484312896437,822802188109671198,12950728941485928494,12818289847541173253,4290588882776230656,801142844882107355,4313106537315699691,12920558204984441739,806348501879404259,6560437387694551219,831771247993993739,12735529650033766577,4297264934719631543,4300463633104679089,6031830638090605493,12947938951708738875,13065984513801237843,1203503096948569056,13236381753537531905,6301399072631076535,13236514209399912887,105472538888879549,4706678398800036112,8133354778975865617,16236001059581853979,76876114055784371,16175524581250162945,1157728230434352661,14769468214002912017,7007901590688872929,1233541124571247585,137272935294501249,1519034116942979195,2167813665536953105,8907588384096719257,1446071055802425438,16253908036671839022,16695372812636305810,4468980755897692161,16695372812636369377,3841062403452247553,4193708452179272467,4157837516725400411,3797435652584471347,3509205276348857139,3334843714279309723,1446807429472062219,8866315839309824267,1268763937670957892,16072007970674774395,2184782045423490672,801167839282142731,1248307118616469790,1225279269904650577,5845094933053147633,2196382305479233867,16509768653065990629,3317849435514462385,6032489614127993573,11185590972181720635,554224319522886459,4297472182046668720,1516318162255756123,1169547474324519696,5839788501865378737,12698879343506193275,13669471293789157303,1025505360122196151,4254509920806648587,75]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_19 : List (List Nat) := [[w0,w2,w3,w1,w4,w40],[w391,w0,w2,w3,w1,w4,w5],[w31,w0,w2,w3,w1,w119,w5],[w31,w0,w2,w3,w1,w4,w8],[w31,w96,w0,w2,w3,w1,w4],[w0,w392,w2,w6,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w4,w158],[w0,w2,w393,w6,w3,w1,w5],[w0,w2,w6,w3,w1,w4,w37,w5],[w0,w2,w3,w1,w4,w394,w5],[w174,w0,w2,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w57,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_19 : LevelN true s16_T 8 s16_d_8_19 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 709 [6897176314741126405,94769885014635899,12698808478751292176,1419050669486158006,8865251993127553808,11174469386325687051,1563130713332592945,12761564424850583066,4259977666618576112,16407149668659497758,2178438729789726897,108509777676550417,17343672430506783457,12818685428514284889,16190974054450991584,12733134147824623121,12686089847823010624,13020716539345547440,18326471464044507316,16190491606764096256,5787654050803949057,12848582067036752670,6161126947020649552,6128085498778572037,16203477435514440523,3473964567663484501,259931283348534790,8987136177088979043,13025754487771880411,5404403026843142150,5624275616678872265,8702763450369030,2039088414435676639,1058521699001073664,5408488145107072176,16134990708644819088,139243161875517040,16159021292725496622,2337569886039729,143557392088165896,12685426291261550827,243729523692473854,9259518941682950243,6126231064309408224,230021136992914181,16936837189676874598,13670598266588237775,12683349771680157111,6464131783995078518,11915216394194525779,13104118469951903157,6752456522362903384,5427881310416647563,1996525148335957269,12779837065243210139,1418938110106802709,2166426153261943582,16509768653066320827,8907581186788498965,445295498798163294,5692583924166034948,9223403150874771460,13019922674487427072,40614901345944836,16933702825182187323,139243161875515247,1216]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_20 : List (List Nat) := [[w0,w199,w2,w6,w3,w1,w4,w5],[w0,w2,w60,w3,w1,w4,w5],[w0,w2,w395,w3,w1,w4,w5],[w0,w2,w396,w3,w1,w4,w5],[w0,w397,w2,w3,w1,w4,w5],[w398,w0,w2,w3,w1,w4,w5],[w399,w0,w2,w3,w1,w4,w5],[w0,w69,w2,w3,w1,w4,w8],[w49,w0,w83,w2,w3,w1,w5],[w0,w2,w400,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w401,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_20 : LevelN true s16_T 8 s16_d_8_20 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 827 [2306489848471893504,13308472481958342934,14341555215656516376,6106517021082547396,16936226251976250549,698111386366148831,2127555518471683,722177518304250987,626153239114408027,39140075002966235,13476089567827217227,16134990140183086000,13742365836348097408,3574470384817145534,12817278053630810545,2167834102225048038,12889686995623639824,5412792592302689047,8867891891996923057,7710266447084421343,11174754054039625728,7161677110127563955,1563207958325846883,1851279833538369054,12797851015363146139,7629584925711252244,3919938612689810462,4194455832377569630,12932996397513946043,12914972657852844856,12329645815389993780,12342876375507209232,12772561765830541614,12989695977323175498,6564587655352922442,11176158637728601521,12775323544243083185,3680376965179706137,1388027066331648817,11390823109503344670,816353591984145748,6560514001589101467,836274872031861515,12735529624264051611,12732714883086790845,3761688987563569331,3678089643891635252,12818488552799870571,801149005832040928,5973055184781304862,12990712583130496228,3333986317904856139,13970328819263097675,4661421208552667907,795804877685723056,5071585391480689380,7233957909674353766,7233984164408910948,7226945371615028324,843374600950990006,866457244984722950,4479707406839726272,9127031361761879523,3108199699742609060,3869483972202060558,807054399745340363,16881257623517539251,4295077501071990305,6624410107695969203,2461420477674273450,3160167481988997771,2178522457034306233,12948043420742693813,5]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_21 : List (List Nat) := [[w12,w0,w2,w198,w1,w4,w5],[w12,w0,w2,w3,w1,w127,w5],[w0,w2,w3,w402,w1,w4,w5],[w0,w2,w3,w1,w4,w403,w5],[w404,w0,w2,w3,w1,w4,w5],[w12,w0,w2,w34,w1,w4,w5],[w0,w2,w34,w3,w1,w5,w8],[w49,w0,w2,w34,w3,w1,w5],[w62,w0,w2,w3,w1,w4,w405],[w12,w0,w2,w3,w1,w81,w8],[w406,w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_21 : LevelN true s16_T 8 s16_d_8_21 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 724 [5627442423574083553,4688780523249930619,2162256815270547729,12889736913373671909,1230908856893906520,3457442969849696533,4256216051810508314,1247798247189205265,16509635350370147921,16190973973969887409,3530839836998165334,4615064567270300474,1207416819425678174,12917471901753032972,4373992715217767223,13488477918740394955,16407146797205445604,2185155782104037810,6574027179902898177,1225261803419974203,4256336208650244411,13309184932024766859,3331275117933837203,1851414007530797963,11626910715651756819,5409345548020134369,1246122371620057419,1288229489084589323,6620605960313495582,1995582260101647134,3320192065679244049,135563534816842469,6607591798428001566,5095096545558347678,6137385623283782661,9224844537782164159,390413147478820864,12686142087435300869,6177736923808466612,12724555381666985648,17655611373409470134,14218117675312245555,16501294260104119984,22523497037497602,6054250794897966341,136774095840019776,12706150251544182912,16193542776498618372,16243170399123476146,2202701195163834773,16797952794954950043,801238175481716913,12819810849540661534,11065591331740668080,16518804008114793995,13065423374415466543,16842224262367420049,13518006949246816340,12912844168739660259,12960020192554093368,3797549555016506167,16153905804079740727,12949007826364873541,4918973010846367299,59]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_22 : List (List Nat) := [[w0,w2,w407,w3,w1,w4,w5],[w0,w172,w2,w3,w1,w4,w5],[w0,w2,w408,w3,w1,w4,w5],[w175,w0,w2,w3,w1,w4,w5],[w12,w90,w0,w2,w3,w1,w8],[w0,w2,w176,w3,w1,w4,w5],[w0,w2,w3,w1,w37,w8],[w0,w177,w2,w3,w1,w4,w5],[w0,w2,w178,w3,w1,w4,w5],[w92,w0,w2,w3,w1,w8],[w409,w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_22 : LevelN true s16_T 8 s16_d_8_22 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 825 [16226921438730323205,1361559588527532881,16145437742646516506,2140301660864623538,1886791715425595867,1490991690925837086,4268011536783384241,4252923325723268784,3678084320375018979,12942000876351085370,12912905614652029241,12912835228723786553,18089607162379737904,18092097746071403328,4270556700143722417,4254559436410668091,16226921438730323205,13065984535971284913,16238601561891229872,792698659135293361,1808390461369225227,799584144703336843,16229584902911734033,13236214800239890610,6464137759586432944,11915211477794640723,6608270872611083445,13081642682137032155,13501147211667688280,13742380984256442341,14043889858027150934,16534154531727781456,11066898486638026229,11066673595047392485,4541287704770766155,16852007708373229203,865228801455169025,5420558472919814848,3906365884314892721,1879603725454423606,1230383878533931355,12797845518610706907,13482002239252941593,18065739237149272545,5063811927867032861,5692829771500505926,7434873789408943604,17734777572518338038,4028862331655309101,4194455832377569630,12932988700932551499,4085762345416252221,7042284786110149451,7689521629462137872,7687997924857090241,6121593018585364036,12768156912941574982,6798101227748856601,554472010539184545,5412781759409751984,2139573850227808433,12815869813797990875,1230940741178175003,384696808267822459,6121887574556532587,14528419866121622485,5902036136152206416,10432020479334641420,12789819146288883742,1563208233113570105,2139732164360773979,12775333018568274299,3680394626085227289,1397069587935355697,7229757235563980318,62]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_23 : List (List Nat) := [[w0,w2,w3,w410,w1,w4,w5],[w411,w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_23 : LevelN true s16_T 8 s16_d_8_23 := levelStep_fast (nl := 142) (nx := s16_x_7) (decHints s16_P 161 [11750079513552425699,12392687075356980659,12942003594947414708,4905618440937642811,3736648156909842753,12951007495877507251,12341177025509428024,12768040960809624747,5412792482618087961,5410147725095308049,1202983457414389169,868204197254847249,16175555548864962683,8889568780118525873,279341354725345200]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := ((((s16_d_8_0 ++ (s16_d_8_1 ++ s16_d_8_2)) ++ (s16_d_8_3 ++ (s16_d_8_4 ++ s16_d_8_5))) ++ ((s16_d_8_6 ++ (s16_d_8_7 ++ s16_d_8_8)) ++ (s16_d_8_9 ++ (s16_d_8_10 ++ s16_d_8_11)))) ++ (((s16_d_8_12 ++ (s16_d_8_13 ++ s16_d_8_14)) ++ (s16_d_8_15 ++ (s16_d_8_16 ++ s16_d_8_17))) ++ ((s16_d_8_18 ++ (s16_d_8_19 ++ s16_d_8_20)) ++ (s16_d_8_21 ++ (s16_d_8_22 ++ s16_d_8_23)))))
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_8_0 (LevelN_append s16_l_8_1 s16_l_8_2)) (LevelN_append s16_l_8_3 (LevelN_append s16_l_8_4 s16_l_8_5))) (LevelN_append (LevelN_append s16_l_8_6 (LevelN_append s16_l_8_7 s16_l_8_8)) (LevelN_append s16_l_8_9 (LevelN_append s16_l_8_10 s16_l_8_11)))) (LevelN_append (LevelN_append (LevelN_append s16_l_8_12 (LevelN_append s16_l_8_13 s16_l_8_14)) (LevelN_append s16_l_8_15 (LevelN_append s16_l_8_16 s16_l_8_17))) (LevelN_append (LevelN_append s16_l_8_18 (LevelN_append s16_l_8_19 s16_l_8_20)) (LevelN_append s16_l_8_21 (LevelN_append s16_l_8_22 s16_l_8_23)))))
def s16_x_8 := toC16 s16_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_8 : 307 = s16_d_8.length := by decide +kernel
def s16_d_9_0 : List (List Nat) := [[w0,w2,w72,w3,w1,w4,w5],[w0,w2,w11,w6,w3,w1,w4,w5],[w89,w0,w2,w3,w1,w4,w5],[w0,w179,w2,w3,w1,w4,w5],[w22,w0,w2,w3,w1,w4,w120,w5],[w0,w2,w3,w1,w4,w120,w5],[w124,w0,w2,w3,w1,w4,w5],[w22,w0,w3,w1,w4,w28,w5],[w42,w22,w0,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_0 : LevelN true s16_T 9 s16_d_9_0 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 791 [11717082897842642523,16774923139434351991,13094697196483371441,18099140344095028664,9563502926656025051,15112723671209954094,2198849205895524724,8278310076358860315,8289350770995769499,13216781159879920430,17339521595326232438,12835869678784327824,2306406096642452668,25620477109076075,8417509569738072560,16103464963653961611,12744020418344302387,17055139141843119623,7710638113193752432,8988253418341642240,13596590506074638087,16865323225611418806,5450123951747017250,3313166792065196282,8264922385094453888,2823170064301635371,2181398870794643239,12045540388083804599,8678281139535180407,2933984839783380598,3292712911992633995,3027227237283930843,8839355081597629003,2495735962913645226,18098672945376732967,12349950085166770987,12295577548299477480,3353644804897155627,2515445567965538891,13302259474642119454,10002076285368048517,9924415727490271672,2459502087749363803,12745945505908335143,9847263396073890492,1975591936218138795,17907485483695497704,6596005832552474774,13284362970309814966,2198367031020510089,12871338259823882740,12701240848275548856,12383538910757895602,10232987081374872875,10518922323962866568,10064034138053917499,3147377167225235642,1991071224090698938,12946506089493553710,2173864348028514273,11725730939930369563,13434056593440553003,9523753546078609845,1971340078585961246,2187375588436741918,12817721614563548699,12818854809096969093,12806471231195952561,13381005630538232249,16879029101931496929,1016583968414804613,1984597055757214395,3135034996595745310,483903259392043]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_1 : List (List Nat) := [[w22,w0,w2,w6,w3,w1,w4,w5],[w12,w22,w0,w2,w3,w1,w4,w5],[w22,w0,w2,w3,w1,w4,w5,w8],[w89,w17,w0,w2,w3,w1,w4,w5],[w140,w17,w0,w2,w3,w1,w4,w5],[w182,w0,w2,w3,w1,w4,w5],[w95,w17,w0,w2,w3,w1,w4,w5],[w95,w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_1 : LevelN true s16_T 9 s16_d_9_1 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 851 [18243838697406951458,13196128486003221120,3295717645464275832,16078448950785483307,8248099138846206978,8985498402510044315,3037316743798704075,2475618780680294235,2454213499433378423,8579017687648362286,578451826346493959,13167978879238761243,8246785584839571313,14640018402650583666,3072060435893111595,8836671401087005244,13092212304524883099,13262535819444467121,17691291959452022219,8278098918894531888,3437058554290709019,13482530585575570466,2842582491384720923,3306122013729649783,1016531976774110747,13678524657895006647,7224273274855653601,10246779198958355517,5412919945137403979,1995360399376718667,2250505248881490718,7127026234003012168,12806135385468200036,3790732679600544577,9634017757683104232,12672181528250583131,2169483857212902856,16750084332764535773,1530645400137518577,14645798206738547739,13197667323760194792,2487947569151177333,2460128884709600434,12065810204560990756,8590465842803842682,2359858955174770487,2854797360311429022,3692044811682391975,4842287914890867659,6590773856828605235,8612983892476290907,16653031003978696503,8513534090881147039,4948158869305979230,15829513443023931051,11214711541259479482,5835059459568414138,12317677010748226218,16924188383607696314,17056787785624497334,15815717394983222965,13196447421705615159,3761407508363070332,8320245411226006579,3996724179409292158,4669048642779690871,13027584493611247454,8935690447141260108,8579018229772824739,12984491201170524983,12997655852716702516,8321728294759396219,13599946947586913139,1714588631563501639,13598545097105282839,130136128695]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_2 : List (List Nat) := [[w183,w0,w2,w3,w1,w4,w5],[w412,w17,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w413,w5],[w33,w17,w0,w2,w3,w1,w4,w5],[w33,w0,w2,w3,w1,w4,w5],[w17,w0,w13,w2,w3,w1,w4,w5],[w74,w64,w0,w2,w3,w1,w4,w5],[w17,w0,w128,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_2 : LevelN true s16_T 9 s16_d_9_2 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 839 [14671458460680108471,14685020906526719162,13598826576385636111,5408483622367050937,12748762707055590347,8986788708954393467,13243816258047883211,12712287366798210844,8174538535174130438,8552432382270730609,3688503314258300019,12955505100899447666,8373093526790470460,8320245548736607006,8320252378745369422,7233957892926865017,2181506278997038567,10050257694524466246,12724144448566163895,8824160973925626895,13225798565764617307,16101559693451168633,8382691731805272659,17831927355216185228,12247318989893252931,1805370841831244579,3761420155225944883,8304201719790597171,8320245793465791351,16651469589290422782,6560119367697057554,17517047568047670707,1823394614386359136,16666486448306734259,3978709506021865265,6143185891685265719,1663823975224642372,811785975852517143,8262467190452696639,12872038092754793074,13598531177460947749,6043558054078561469,16098991014376824585,3007474049459620996,13597153617813028019,10439113911431901740,13167596845335776435,2461413508762181868,4765503237547764511,12961995392180679202,4480163235874392876,14749329870364619487,481617638640237744,7835334175635125867,3934864262460853083,13237783734552999734,16961796165508185522,12388103822762077878,13414916407467041460,9689338379782108958,16946178001962671851,3116054124221410283,12356390182384793387,3164670934862211883,7112920364441398030,3205076306759956459,3182825763089623911,12890053575478864875,2752507664350520500,3037029628350084279,5435479898178470950,12833902422854951396,7233592874436862761,12865529928248208996,12883428710775988776,16335950158672100140,2656600954470850369,316485507385533486]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_3 : List (List Nat) := [[w17,w0,w2,w3,w1,w4,w28,w5],[w42,w17,w0,w2,w3,w1,w4,w5],[w98,w17,w0,w2,w3,w1,w4,w5],[w12,w17,w0,w2,w1,w4,w5],[w17,w0,w2,w3,w59,w1,w4,w5],[w12,w64,w0,w2,w3,w1,w4,w5],[w17,w0,w2,w3,w1,w57,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_3 : LevelN true s16_T 9 s16_d_9_3 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 976 [5072920543711633890,4270739467133004544,6590517709023962036,1993810887912928859,7368562312865338452,3934789708154036770,2751183386417785270,443081497585533478,1624428384502309378,17322346260093122738,12345962841879918314,453379979304264226,1977558122969328555,2533752095240267682,12890018090420706082,4765489150133717804,3037029628349653026,14317704263943013035,813949458269423682,3076488794300133556,12342876376548027182,5972430486072451614,12991401363177231682,13212267680904731498,13129741804750451781,5238402746810762345,5527829087394127636,2642282893050782459,4928743552409365022,7053845855210259124,7359368539299097419,12891068250496050786,2469699251620457322,12845465025875682852,12341177326063862826,8771248144382190662,11272954021074940315,6868547020248908187,8174439312093036313,13508291427346510193,5136152271503443783,4923916900552607071,8017746491488945237,17055893228675079755,16087780665318486880,15837888049598391106,5431873638099114955,14684950542326883476,13597327959102573380,14649284672583676777,14628925655713449476,13009563856111068875,13596520537766445384,1066222119125141004,12989731299127608390,4919694876629224636,12780297322840330033,5311919129462852796,16960189796064129859,13104344047877892924,4915667157759013581,12978015288556210039,8146039176590271169,813942706833495159,5148871422021157044,8391460097586345079,6144129537401126836,2194457358615999172,2158425018470622532,6937909999909487681,5419777880214488166,5437749053715936331,5456872592797644363,5045830675311864606,12891051024410326598,443147580392647530,2163605145737643558,13124320633184367638,4929948337796408424,4948158870820205771,13001117167342864043,74]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_4 : List (List Nat) := [[w17,w0,w2,w3,w1,w4,w5,w8],[w49,w17,w0,w2,w3,w1,w4,w5],[w0,w7,w2,w3,w1,w4,w9,w5],[w0,w82,w2,w3,w1,w4,w9,w5],[w0,w82,w2,w3,w1,w4,w5],[w124,w0,w2,w3,w1,w4,w5,w14],[w42,w0,w2,w3,w1,w4,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_4 : LevelN true s16_T 9 s16_d_9_4 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 839 [4991172827244954596,5423606352398539844,13038534395915646027,4542799464439198788,12918359428108172102,17168223039154033139,481636684622214299,4764316023303454971,7723198032531178048,4954509362632863220,10037185744150498113,12051055242642321892,4957136576867774948,8378018343262934004,7728985326105348967,7232889207725110939,17385173743448637794,8049282101759362093,12989619788961048548,17502196838553044047,810846649331352365,7234012893811731380,434041030021768774,5052482730821289574,4928033527953309726,14743505229859549108,3502618103267698163,9736374234962096616,4540165504890619694,9476664313454051263,16727826934468048971,4350465121427174577,16098543338595683679,16761207066608601731,9837472270199064689,16756892001600923739,7545517891925270881,13816128184098254987,13559041693692218866,16107256625845493755,5751692598092271442,9563564790225018720,7161677110082582683,7509811984976977539,14656511313629898598,9923764833996467382,7374246759742355611,15091349639576676502,16082977013431662581,12927053334128518498,9819347108019625778,6948832572645111942,5443084259226598454,17734755193278604008,13442025154180413129,13270891745038213800,16117180593790819205,2170752512647932002,2198287346864890344,12337390397221449243,12337957198041494323,1970621643694510899,3594358362732190478,18270890501685509659,16263030469444034315,16263030569244535601,1953202362289204017,1993738089688603403,9923183372310111003,13068261632544298377,3352007143146085562,4197833259111327307,7234017258529758058,16725967594101572708,2806561258873587132,4775704697084280669,4806515501328929381,9842769510676376421,10795012418317302168,187]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_5 : List (List Nat) := [[w0,w2,w6,w3,w1,w4,w9,w5],[w12,w0,w2,w3,w1,w4,w5,w14],[w0,w2,w46,w3,w1,w4,w9,w5],[w0,w2,w46,w3,w1,w4,w5],[w33,w0,w2,w3,w1,w4,w5,w14],[w12,w0,w2,w3,w1,w4,w9,w5],[w0,w2,w3,w1,w4,w14,w8],[w49,w0,w2,w3,w1,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_5 : LevelN true s16_T 9 s16_d_9_5 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 915 [3502520114232149767,3316743310399025895,1508847660369213383,4467201997751578752,2409194951247907800,2805826131429875456,7124418291488058544,13731197847186830269,3548566024618050740,5694224634978828591,10719980934654029678,8102107446816590711,12713785492266071824,13744349135169699516,8609966305488780471,5497930806870275264,5492687986727612267,3510115214495954795,12748483151290544311,6795352105981620448,13230339268879824361,11208064863107255160,5136152465579580315,11392751064968835561,16822835129857285819,17343655797882678193,11002496986065188729,18099416304961108766,13527509882260536251,12942066268935254903,8603972552810248052,7379260566771491683,3919885651577108072,14658291437246146102,11203183136798035446,10837444757898622135,10103675192039862384,13147542744348881683,7558411539320300467,368718709527958854,8553292494914599782,8408672904859580022,8966525810411796679,7329222926613313142,4463503151264258842,17394791182221948664,12816114211235865133,13230283442942246845,17395204098452720505,17405411391933475652,13185408754244847661,11095058446179291062,12912777751327093750,3723125657777150769,4869270041780763827,3347145910334755635,3330254382682043251,5383713320881321835,3331695268733826219,824360248577586864,12181659879230878007,18099464009813111268,11177499066973302283,16093710392009110580,17711351893459571444,17732161771276943181,6129947836478084164,5148868339067473398,8101578937281574007,12980815109001535239,2204238247408390721,16823646707199293205,10898323749435882580,6607600593455841054,17984091933166017307,13373891615185803620,4463550118659488153,13338285034034895657,9345171654611694001,17766545437081964985,4048165457896794482,10894035909040702175,5618773659082874718,16818959319172844526,1814380327989908658,11077053759983521467,13712223976159923019,7234014553019039087,17298299911730934884,4568268336000253842,4464789710231696451,11219286248526922955,48025]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_6 : List (List Nat) := [[w0,w2,w3,w1,w4,w9,w5,w15],[w0,w2,w3,w1,w4,w5,w15],[w16,w0,w2,w3,w1,w4,w9,w5],[w16,w0,w2,w3,w1,w4,w5],[w414,w0,w2,w3,w1,w4,w5],[w125,w0,w2,w6,w3,w1,w4,w5],[w0,w7,w2,w20,w3,w1,w4,w5],[w0,w2,w20,w3,w1,w4,w5],[w0,w36,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_6 : LevelN true s16_T 9 s16_d_9_6 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 862 [7863812365251156451,2204179923096958716,2158102300779022067,15132029256209761269,16860401902875175420,2204286854749085489,3596636618560847347,4151389991562822623,8039821018356725225,6004234346741575326,14973272834050315091,6817267997141974523,6266120933714667951,2160231792220381180,6816408872198648646,16086210996392805343,5273138924461617251,13351929045170679705,7234864775411820137,10715393460551469926,13517999281429768603,10620441624790133049,2203921139943511582,3024556279829062502,4856602865403753247,10836844011602929219,8039856167534368318,13382810869849337502,4967675334908819104,17345775452512368820,17644907286553209661,8040255312713304990,17575656288430515870,4464811016336284150,11499325228719863385,8092943456240873971,12745672618684302747,16073606218508513717,423333808511628897,13527049340554136464,14371516073750608824,13483376821520680825,16821350460016171806,16985676442997353393,12775307164592422912,1514529211068384516,74511203376403167,8608543670806498171,13188518189920993280,14662791192834175753,500812253429879,14684864027264811016,5765927449983236064,362826419073781695,14684842065162369285,14631263286389141623,11529298612373408747,12877805052209571630,920887153912392562,3361581738322951367,3146506212274252215,3313147713551858346,12158130924278164185,6567913103850711643,17871939966302124215,45845207538491319,17605380085935879864,3107966142369482269,6785643099435706151,3361720134462217712,3130761190250606807,4818630860491322227,13225851319310601342,11592162886354642857,8480511888992478369,4464707561869391771,5061469678893476717,5419135331593041076,3562874269062871988,15512382235292929467,17488651289476904048,2160210090897673533,16905292243787446839,12722092735015362083,12259618883319901686,11736194940221569579,3313149292499902121,3308663288604950410,1882870450629534]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_7 : List (List Nat) := [[w56,w0,w2,w3,w1,w4,w5],[w0,w7,w2,w3,w1,w4,w78,w5],[w0,w2,w3,w1,w4,w78,w5],[w200,w0,w2,w3,w1,w4,w5],[w0,w7,w13,w3,w1,w4,w5],[w74,w0,w13,w3,w1,w4,w5],[w0,w7,w2,w6,w1,w4,w5],[w12,w0,w13,w2,w3,w1,w4,w5],[w0,w7,w2,w3,w1,w4,w5,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_7 : LevelN true s16_T 9 s16_d_9_7 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 859 [3295116657892141490,12851912874949915275,3310746382221085480,12887035089726517946,12876014669431186091,3312028588085018818,11719116280533827333,6786536659600188066,14028763963029496543,8205280004296585904,16765312240351603466,9318756354697666081,16098961777323176072,12295364267760941138,3353644804897155627,16733702735699552843,13284361853618129057,2198286768013859720,16324288301995767938,9982402483877755009,2157253944981204472,13043028283773419719,9390813949944787634,17697804950785602952,9635605121818023709,2198366985061251211,10053644652557929519,16419852147355034912,15792735613523702452,17909276587844673759,9358264226529422125,18058215919137709904,12258265617168771660,646912658772831674,12817858185661823658,13106041156001485282,16311657289153163745,17417816666733142705,13670881872626816301,15828640748854238120,11653804800281849274,12286072373324188586,5196576391939400120,3134982673519510242,9358341155201333291,6603884205763664773,3057482194719857422,2201893748604002978,1034465321075482139,16263035082965627368,3110617248450682497,6489108234898189090,12707484684746089137,16768789965112159734,12879647166697253664,12879647166694107941,3108242591174503202,2475619884516630363,2500256605271088939,1218420177501336107,16070500119629991952,4540688133220141185,4463696334484714437,1016593207530754814,13814704094056225627,16069899553442945805,14623876400880814721,3194726563670860402,477627807890734075,12865529722044558875,2677707607384203816,2430733106482886946,1016544850657566235,17573520924202820018,5648040942626387997,17301734662967678511,3312547488471972706,1016645772994185461,17054135833264572332,13861230237097820616,11736245079998594997,1966748256691216270,17806654289064434619,16135440480585063963,14572416976010067057,2159625675676950218,17319586899750283352,7718765002269362205,1192077381867790776,16264823025506487212,3169386986718838257,1967653825820221420,143137672]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_8 : List (List Nat) := [[w0,w142,w2,w3,w1,w4,w5],[w0,w415,w2,w3,w1,w4,w5],[w0,w2,w193,w3,w1,w4,w5],[w186,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w121],[w122,w0,w2,w3,w1,w5],[w0,w128,w2,w6,w3,w1,w4,w5],[w194,w0,w2,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w4,w28,w5],[w0,w2,w94,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_8 : LevelN true s16_T 9 s16_d_9_8 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 737 [16732903583160692315,13094415725801628081,3038161301901260216,5440961546020910047,13525120827203564264,16725835884031061477,16081117503954215345,1289633349000936833,6565715124594848034,6596467076911291275,9417792848527532558,12889789980426299467,12838393313605182907,9358957111148224130,2173940226275036030,9838597755735631027,2158946623197407387,17754084680059630312,5617074141668265789,5448031304591035337,3423263186812123483,16797946254807314987,12894634913560650929,12804218289038352825,3292935210494009579,13525923440647293842,3324186170630912952,13483376798824906815,2500027889794030366,16744026204615193065,9947883469231754737,2202793186246470443,17431198075249276392,12819811122340305181,17431190046989259236,3141839025478998541,13501371582381285163,2732473497263660830,4638775954213297959,7718608884518240352,2471109166969343052,17375532933329788400,12890018090391321645,17636626114559531821,11699276469571295517,13178108526459495858,121679850958233122,13250200530811093068,3340434103305373154,3311987651669193627,17787879008717632380,13482540533645103709,3906369368245349915,5259612491997243446,1954148614306396111,9836345929130698782,7574474443967299586,16945686311264583776,2191925841154306784,12836017992041345186,153159955982787106,5404919947044454958,5404384470249716480,1178635785292746827,121765543798659931,12879220896675071237,3067478016637665826,12691179531448488075,12875796690605452034,12877688751801465613,482413385273713334,2159952240234752768,4103231958911467449,11592014954646605297,16263035804991864763,6910132273177736625,16139734610429370128,13524794234515457589,3396042400015823585,9358957111685103244,8946104]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_9 : List (List Nat) := [[w416,w0,w2,w3,w1,w4,w5],[w42,w0,w2,w6,w3,w1,w4,w5],[w42,w51,w0,w2,w3,w1,w4,w5],[w0,w116,w2,w3,w1,w4,w5],[w0,w123,w2,w3,w1,w4,w5],[w98,w0,w2,w6,w3,w1,w4,w5],[w0,w2,w6,w3,w19,w1,w4,w5],[w0,w2,w3,w19,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_9 : LevelN true s16_T 9 s16_d_9_9 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 852 [10996570581903583674,15828642685914950312,2173671273579392442,215752638512766507,16263034945413218786,2172742894827478657,12872028923623057962,12890018090391313169,153803131639225133,17778716139723038754,2173864396658010968,11681892185428403952,2787816002953029042,13477027404073525803,3111472456207960939,3037308972414711778,12761840329526942506,12835973101445785377,13288752675092073256,12890897905150013060,13066401045743896714,3358481917325683538,16798007581240125627,9405910630206647937,9842759823857412488,16479624739999376824,7616402505616974259,7547813857166664159,11880282197597750495,13021236608495576242,13022692391841282993,15712488243345617637,12818566022313588943,11173682127398285793,16550780418023079740,12956362528460239377,10041653583172325311,4187768272492113499,13318091876045282299,10068794287304945284,6493611224307841979,9505889251436130834,16070814807703337758,410209225592013217,16073353325084720896,39169795456829138,15842259102170164721,2462965280175872811,6926538885481017344,3110838361993011264,11698955597745610987,2500098311796237744,3099041701734523570,8799453131000914446,1882479949820384,153881873362919963,13164778359521149442,8072420885807675058,139947452677978048,14662796483923244823,16075237665036289915,16076339799165700257,2157754149365554081,17847768459097670346,2163899699324243517,8770609704746791019,3327581687523590519,11664061226021503296,13248406528810108607,8176227725044660088,13248406528772370801,16074456141756664701,16099078942290212066,2157701268480324578,8920359600816614187,8552400692156529611,16282614354178505683,18210247353613381875,17833725896443770740,2160098016956112865,17614981930012334939,11253919611711613213,9060320749675103631,8394181340634250395,8770650097848188447,4171141675956352139,12817037225170285643,18209402896682105654,31771508]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_10 : List (List Nat) := [[w95,w0,w2,w6,w3,w1,w4,w5],[w0,w36,w2,w6,w3,w1,w4,w5],[w0,w2,w6,w3,w39,w1,w4,w5],[w38,w0,w2,w6,w3,w1,w4,w5],[w38,w0,w2,w3,w1,w4,w5],[w126,w0,w2,w6,w3,w1,w4,w5],[w0,w2,w196,w6,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_10 : LevelN true s16_T 9 s16_d_9_10 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 806 [13220071588086512657,76843841678863545,8576832171779993873,14640771111437070641,1231373220208213175,14662448322482933776,1690836451719622859,4688646408164675601,1663935737303649143,13239659025726379799,8871513412934088636,1242474263299694066,3106957183410642417,2716002773420335134,16292631412965547810,12330275367203036929,17776238360058573282,11719134917645491757,1225279394750160866,12889982804627099905,2305880256749993506,2454486028032285711,13239652576015681281,17375483757762949810,1347239387261483805,12835787952116695519,178784035976134135,2495594587763114498,1634836454629705746,12878239788363225856,12744952897845562157,12831338157154939570,15842294438929599239,12684018916384442546,195821610861048503,6558052987229598238,2934291045101067042,13669038063891456731,153687682371980077,2157225467590083106,135866523016360106,10309270210160257822,3129476977122812459,7710180154512773602,16336774848395522049,12298963206578773509,15828105999470946971,11869953346168924346,17500895493606777039,16333052883366554274,17775780233899795121,3360299565493241389,2157327762940357163,1229977337158086668,1288625616133947671,12759096940345495569,1593044872641773606,2163894626630574609,17375550461073038955,2462099153700958904,2453946134587114027,1635117929891633170,2500270333976779537,13236844230230544914,17397790201273825202,12961748142427024413,2378218492758196711,16695127361682768609,1231821432885902081,1157852778573639903,1259651195775052561,1807268026563436016,11389796400730542443,1795186299]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_11 : List (List Nat) := [[w0,w2,w6,w3,w1,w4,w24,w5],[w0,w2,w3,w1,w4,w24,w5],[w31,w0,w2,w6,w3,w1,w4,w5],[w31,w0,w2,w3,w1,w4,w5],[w189,w0,w2,w6,w3,w1,w4,w5],[w0,w2,w6,w3,w1,w57,w4,w5],[w0,w2,w6,w3,w1,w4,w5,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_11 : LevelN true s16_T 9 s16_d_9_11 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 890 [1158848567511945696,3310154241942204672,7710285792998973654,3315049092944982751,16175555505016406273,12716758058175299620,3311184849462559006,5477807611857526911,1157715032003308288,111197671994011905,10050635478928685825,8929366866866453936,2157224681843790187,890885139015401564,16586180965338952965,4256732576766227771,12748316163692098971,2157289832201826318,5502002619813175418,12948322881284866133,15797373207125695219,4286034795023370416,13669472360182374203,5709433299070027955,13059224156418027000,11249415431775006195,2157630745461136885,1234286469429924284,17848073946181737393,2170720585039059725,16073648200628673776,12817278054167814049,8867655905002459622,1231649704124067870,1495721790105719061,16221256749764441777,13969983186911225785,6563346240104697631,17850211595127222688,17424953988114899789,16091501201125747997,16090268488349038033,8869008364421536688,5923117160969723,822757200159770545,797160325543366667,13236281273453360817,15122894819868740438,146085550793623303,626241217201439278,13668665699558338955,11321474151804377271,437377823829045728,13744625083619743236,13025754481494126599,8868115535222013974,16935698444205928928,1170355433996241681,1008436919280124049,1157443800503353803,13742646832335927216,6935652142160938679,332992602329702464,9223512774853475847,12758342465182771936,16091657039105754292,17654193022875733457,842255915818200877,845462890713571152,74502988975374000,15782777873916944523,7710280407402852832,5810188893166633551,13889171979245957599,3311483745801595648,5483683155573492871,14360948921090198635,54569896081556673,16135007476155277064,30117834049392355,13835651793356352363,126609544645181476,16085568157670656875,822957768763443459,10451648256564726528,703088462888039625,2021158884949357489,30119809832254812,12736468574276681835,3236939331552723208,13742381039220602544,12686006521272582071,199363667190]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_12 : List (List Nat) := [[w49,w0,w2,w6,w3,w1,w4,w5],[w0,w2,w3,w417,w1,w4,w5],[w187,w0,w2,w3,w1,w4,w5],[w12,w0,w69,w2,w3,w1,w4,w5],[w0,w69,w2,w3,w1,w4,w5],[w33,w12,w0,w2,w3,w1,w4,w5],[w200,w12,w0,w2,w3,w1,w4,w5],[w12,w0,w418,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_12 : LevelN true s16_T 9 s16_d_9_12 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 865 [16150031413299507312,12748828529229344802,12686711884594825988,986529144459266824,433478259038150779,2584952355626500,9223512776143293547,361612538350182368,12685426611756195664,845462872070561264,7714296793962905264,14357060769226157035,5419861211100247928,9635601328499714366,4158947133033958174,10656844432215226252,17571758988902397470,11190208447893969485,2183044253246655307,14533413190281507305,1989197558680788464,1061471941482470158,13338831462895501777,13514101659269803668,1004515051964185483,935617379469167771,1291332296198828521,4520275446989917213,14345951336815374825,4347409271482036505,6130460470606546257,1231584158415143228,8736724304648423239,4663208082991772788,13005183117597717541,12994498712780372152,13228290727734953311,13940641633789512571,1444260493618379523,6144069275592627991,3837265942510504772,11490786870790974876,14368439338355880826,8914210650124952889,12944556946773096347,5707385340050004829,10050265577145229125,4371297019375597748,6072352292324900783,8463518742755097669,5107608936728773972,2400728352141950452,1259302626698924465,10453225897527943089,1232234878640133095,2283626256829255952,5148867948136437009,13189763977203446135,2164900273464637200,4661761151408894321,8240195453788927061,2459776501578605138,13340265905048920827,1230908836808694561,1229730887707713973,5841539329344844075,1972102945430417947,1016442294693397246,5769359271710011877,2429042057466413372,193983538337528347,2428032857412010300,5777592625203191847,12804347384575542779,3148500687956065201,13340265904787824674,13524794229417687985,2369374861257480993,16262566540209032731,0]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_13 : List (List Nat) := [[w0,w190,w2,w3,w1,w4,w5],[w31,w12,w0,w2,w3,w1,w4,w5],[w12,w0,w2,w3,w181,w1,w4,w5],[w0,w2,w34,w3,w1,w4,w5],[w12,w0,w2,w3,w1,w4,w81,w5],[w0,w2,w3,w1,w4,w81,w5],[w62,w12,w0,w2,w3,w1,w4,w5],[w62,w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_13 : LevelN true s16_T 9 s16_d_9_13 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 811 [16765383712486435258,2158000374146604577,13450715531296432021,10212153518134561704,13428482539031738443,11738838770447015851,12819529470287162344,1519716045594460642,1230065100586620689,16091670567477502431,12744917640693029857,1229501480450724123,5618154640596741648,16504304299309863267,16221415407550026001,846133436747161089,12771187858587300325,4327591915088329823,17848079444018905793,12762632973698425677,868081933726382942,8501412069237380357,3197473530504936443,156517684885893861,5765381768651877403,10019588948571679493,1351379784716962737,3174029536860573717,845387621790712081,12690669565870017419,13045796771726483638,908353967852621311,871498315283096031,18144722315973280012,13898008523200015373,6106276791195314,1183046692463378625,1779138119530120159,986810623751556235,2157508161642934667,17348160480752659438,12757875168316948746,13889219989978842358,2158843162405858048,5860680010617974799,6132100615754830165,10641884073933754875,5860679680882461486,2203763616716548398,5887652901083418625,10456953783495236434,6456345041761442745,4508154149633348329,10041262652972277393,1103482770536577419,6896583263796542547,12949343421001230652,270743874571460441,737283275652763899,9159934274592434523,16828715653813483922,12951038470349497075,12627703786452677565,10716750276364816019,12763607138139458457,1295648086422526737,5841476550319513521,1844506694928912657,12651061739410029329,5841539328984034963,16239577698108041502,17428747703693692561,6563346240104374038,15788986633398360480,2159919878769008635,1584453516386130223,6167401070287679,18092623331628424689,50241457]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9_14 : List (List Nat) := [[w12,w90,w0,w2,w3,w1,w4,w5],[w12,w419,w0,w2,w3,w1,w4,w5],[w12,w0,w2,w3,w1,w4,w8],[w12,w96,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w4,w37,w5],[w92,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w57,w8],[w0,w199,w2,w3,w1,w4,w5],[w0,w2,w188,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9_14 : LevelN true s16_T 9 s16_d_9_14 := levelStep_fast (nl := 307) (nx := s16_x_8) (decHints s16_P 714 [6567338239152061205,8673360815738445649,6365929014039567541,13104308700952762667,3356511617641067869,1968731843659913547,10040978458115461557,13517925821961859413,3178984888986219241,5661798839429432000,2205059435046715029,13311999142614511883,831894393309616912,13105963858495081419,13672278316809236715,16790912511937396144,16191860614093650869,13308331173326232432,13466289623591858360,2169533304571597035,1998203086285216229,16801922010893433758,13483373676349942705,5814406299520797454,9345168667638686175,13173555623620184091,14957784326467465407,11064100433118861718,2044020367081294731,4692176846721058301,16076445151573606297,13338285034188159873,11506973032750748081,3357637587675774238,13352925209466368479,12805178454353769819,15122895046962584449,11046092410835394487,16985532396661879993,7999844241031175060,12726639415137794907,3906369231514106639,16480333767562382134,17432226586833946753,16483121086758637385,13169637514676395873,3487157623033293752,12820549356696237019,12746517014768103652,11173073464347008507,17428747702840826811,6594880126215536412,15784233914694781832,10020028917553876401,13513911304440220491,6435375663594322827,13483296850911240945,869735352338081822,12818568264320069825,5471625039120216555,4560729630036846622,8349474657826458365,16793443344724571325,2198008098345148033,5437804908339720783,2182872068598652702,13351848114985919711,5419578808051073252,7531628655118903614,4818632482981147103,16086214496647176043,13022638507148226996,2182942389896321940,1005007366369702376,5412924213579276156,11173960313235171614,4331160030642286396,14969881356083118719,1971184771547209363,9939812420838710030,13378327521061362683,13514101040798707352,1004628171025005451,13483376974938897224,126]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_d_9 : List (List Nat) := (((s16_d_9_0 ++ (s16_d_9_1 ++ s16_d_9_2)) ++ ((s16_d_9_3 ++ s16_d_9_4) ++ (s16_d_9_5 ++ s16_d_9_6))) ++ (((s16_d_9_7 ++ s16_d_9_8) ++ (s16_d_9_9 ++ s16_d_9_10)) ++ ((s16_d_9_11 ++ s16_d_9_12) ++ (s16_d_9_13 ++ s16_d_9_14))))
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := (LevelN_append (LevelN_append (LevelN_append s16_l_9_0 (LevelN_append s16_l_9_1 s16_l_9_2)) (LevelN_append (LevelN_append s16_l_9_3 s16_l_9_4) (LevelN_append s16_l_9_5 s16_l_9_6))) (LevelN_append (LevelN_append (LevelN_append s16_l_9_7 s16_l_9_8) (LevelN_append s16_l_9_9 s16_l_9_10)) (LevelN_append (LevelN_append s16_l_9_11 s16_l_9_12) (LevelN_append s16_l_9_13 s16_l_9_14))))
def s16_x_9 := toC16 s16_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_9 : 122 = s16_d_9.length := by decide +kernel
def s16_d_10_0 : List (List Nat) := [[w0,w2,w11,w3,w1,w4,w5],[w22,w0,w2,w3,w1,w4,w5],[w17,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w9,w5],[w125,w0,w2,w3,w1,w4,w5],[w0,w7,w2,w3,w1,w4,w5],[w74,w0,w2,w3,w1,w4,w5],[w0,w128,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w4,w28,w5],[w42,w0,w2,w3,w1,w4,w5],[w98,w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_10_0 : LevelN true s16_T 10 s16_d_10_0 := levelStep_fast (nl := 122) (nx := s16_x_9) (decHints s16_P 830 [18346358230908354203,13092442291457383169,17358483429396951765,1034661726980357149,16554019356012337995,13897841272862126512,16263034945413218520,2655468582893985409,3124405204240874123,10445176007689091803,11509823283870541343,1052640665260415479,13428508932251229019,6572150507966061477,15400570955988163355,2429750401705323299,12806113281122507693,13380678767527828722,6593821497078380984,8218907754473790967,5440612780224221147,6121719442092048631,13249868347897411515,17431390069749770683,18220106000083914657,1124490810767355889,13069973190762438131,3312132891399279336,9941431633707470773,13438566457923467023,16840289113896652777,3424391441873908465,13264778204566539147,4578291129965223413,17925655599657053572,10055503273240762141,17927013226847171039,17633108628958656851,16130683293843574301,3431104302287812706,9193167257264332283,12822979298363307196,13381524608744028031,1030062855740043492,16482173940128238475,11170947929893813680,16842249727885855502,16725888935429518524,16112768893967135473,16797946254807314592,286464621875082417,11940654829765708623,9930964029840039563,12807335187118342959,12516262644496577000,18351970070988532699,18136475877974604290,16770193068113563468,10209479647607891379,17921425686119430235,13314661343846894515,13310098544127767217,11172968485313164721,6618899863693893259,6593522420070439899,13478810906529581838,8064249763921075803,13094411499490288888,11424398995950514920,5448030768634900968,6583001192076720175,17488247697560488440,5425460520496810825,2158553207749534904,16090195212555406296,1287908429857665410,9635724210419655860,6561264232162506843,12838392749544028251,10498423658351014372,8003163606183358905,1006959076756669177,5442683494020509612,13636718918220094299,13112482879431356897,13295958912840629295,10020046875039167924,206984487849631259,12817734581939451325,13094361815415741317,13380675759869322683,1949701963555860705,17357357512309980735,1953395776081882909,16552057553343853752,1007066569994777008,3110786735727911612,13311529941289783775,13092445366705566139,13525919759101703601,2892069975910114747,17489934877997109055,13527601282654142765,16552627880616246145,17706101739903891888,16094698880902257541,12803986304919780482,18419624558840230117,12032704371238375334,13539423437669577295,14703689418878870964,12818566022313590687,251451892085217]) s16_cfg s16_l_9 s16_n_9 rfl (by decide +kernel)
def s16_d_10_1 : List (List Nat) := [[w0,w2,w6,w3,w1,w4,w5],[w0,w2,w73,w3,w1,w4,w5],[w12,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w57,w4,w5],[w0,w2,w3,w1,w4,w5,w8],[w49,w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_10_1 : LevelN true s16_T 10 s16_d_10_1 := levelStep_fast (nl := 122) (nx := s16_x_9) (decHints s16_P 500 [17652342266221563772,16767481774345800799,9003531072822177201,2440906046768706015,17982798501188151539,18280648253396179941,10355449202403381293,2245358808297602036,10312833971781180917,13788366184829940922,2160515881423216116,2161059274927759162,15816232714866768762,12258219635252416350,11190062939475587560,8001485242161122123,12746508460159134972,12819529923191080117,1030070096357130724,16767080492634426331,6812744531399730352,13020444314025495371,500690775836609428,18270993311356760543,3310831113162398691,2151015620995156842,13374052609419845083,5445202736642517236,3353964679446400651,14213253838397086941,17431388764272311193,7574475925633178561,13505885968260643611,17427726674058358411,3961964690295995141,17302784659655422440,12889829722984341462,4488852203736709556,9562743880142036667,17316092881278819147,10020029324230451092,16983607151747505995,5445746903598818481,13487800529381641179,7273846357200948043,16354347046581772168,5421803945128031823,13358795503760427001,8041629700199135643,13270692137813998987,12806139135785442180,11482923818049640843,2159926047949914075,11077699469125045195,17985489649690187961,7146642622374415149,15822045851887966651,16984398802183736139,1029994956685698226,13279808305440377755,3178965986136600804,12889104063800217163,17401899004032378038,17797874845568339958,1029954274671780319,5441672943157090747,16075583269429099278,13023160107743575744,5411969894163659163,205876232952251]) s16_cfg s16_l_9 s16_n_9 rfl (by decide +kernel)
def s16_d_10 : List (List Nat) := (s16_d_10_0 ++ s16_d_10_1)
theorem s16_l_10 : LevelN true s16_T 10 s16_d_10 := (LevelN_append s16_l_10_0 s16_l_10_1)
def s16_x_10 := toC16 s16_d_10
theorem s16_n_10 : 17 = s16_d_10.length := rfl
def s16_d_11 : List (List Nat) := [[w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_11 : LevelN true s16_T 11 s16_d_11 := levelStep_fast (nl := 17) (nx := s16_x_10) (decHints s16_P 60 [15688493467772333467,11222296365163723188,7061098427663890703,4827223003010927499,16077795338470674703,12752150945943470323,13267476207143686027,15835216746288718328,6985662935280235615]) s16_cfg s16_l_10 s16_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 12 := lowSearch s16_B s16_l_11 (by decide +kernel)

def T_raw : Nat := 18368756722982119552
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_direct (T := T_raw) (Tp := s16_T) (V := 12) (by decide +kernel) s16_B (by change LowN true s16_R s16_T 12; exact s16_L) h hlt

end PEqualNP.Outside.L_meta_133471

theorem PEqualNP.Outside.L_meta_133471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756722982119552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756722982119552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.L_meta_133471.upper, PEqualNP.Outside.L_meta_133471.lower⟩
