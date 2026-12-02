import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128489__k13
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 18374966859414961920
def w3 : Nat := 18446462603027742720
def w4 : Nat := 12297829382473034410
def w5 : Nat := 9838263505978427528
def w6 : Nat := 17294086455919964160
def w7 : Nat := 3689292520605548544
def w8 : Nat := 12249977906276641280
def w9 : Nat := 13889313184910721216
def w10 : Nat := 14699973487531969536
def w11 : Nat := 18446687779573189836
def w12 : Nat := 8574984534393648896
def w13 : Nat := 17361376567555522560
def w14 : Nat := 3674993371882992384
def w15 : Nat := 4957412933946328268
def w16 : Nat := 18229723555195321596
def w17 : Nat := 3472328296227680304
def w18 : Nat := 18158790778715962368
def w19 : Nat := 868082074056920076
def w20 : Nat := 18374686483949813760
def w21 : Nat := 18216212550151634124
def w22 : Nat := 67555025218437360
def w23 : Nat := 6124988953138320640
def w24 : Nat := 17348130476094714048
def w25 : Nat := 1080880403494997760
def w26 : Nat := 264913582878960
def w27 : Nat := 18229670572478745804
def w28 : Nat := 57421771435671756
def w29 : Nat := 4919131752989213764
def w30 : Nat := 14757170082422194176
def w31 : Nat := 14700029562624999168
def w32 : Nat := 280375465148160
def w33 : Nat := 67818908009165040
def w34 : Nat := 922126094231669964
def w35 : Nat := 13889366167627297008
def w36 : Nat := 18432388630850633676
def w37 : Nat := 13902824189954408688
def w38 : Nat := 3526372316402430192
def w39 : Nat := 225176545447116
def w40 : Nat := 17578393774649966592
def w41 : Nat := 1152640029898506240
def w42 : Nat := 18422818335611355050
def w43 : Nat := 9799982325021313024
def w44 : Nat := 14757451334060670924
def w45 : Nat := 3746713415867891712
def w46 : Nat := 14757448241684217084
def w47 : Nat := 3458817291183992832
def w48 : Nat := 18442521884633399280
def w49 : Nat := 1081144286285725440
def w50 : Nat := 17293822573129236480
def w51 : Nat := 14916149568230969088
def w52 : Nat := 16927600444109941482
def w53 : Nat := 17524350579108937728
def w54 : Nat := 3689345503322124336
def w55 : Nat := 868294004923223244
def w56 : Nat := 1085086035472220160
def w57 : Nat := 4539697694678990592
def w58 : Nat := 4557361348983324672
def w59 : Nat := 18389041707765399552
def w60 : Nat := 18446727516610621680
def w61 : Nat := 17361588498421825728
def w62 : Nat := 18374702976624234240
def w63 : Nat := 17361377598347673840
def w64 : Nat := 17524614461899665408
def w65 : Nat := 18446726485818470400
def w66 : Nat := 14974187289516638208
def w67 : Nat := 71776119077928960
def w68 : Nat := 17216961135462248174
def w69 : Nat := 9857404096456984780
def w70 : Nat := 18374910784321932288
def w71 : Nat := 3472540227093983472
def w72 : Nat := 14771525306237779968
def w73 : Nat := 17578658688232845552
def w74 : Nat := 18432332555757604044
def w75 : Nat := 9847833801217706154
def w76 : Nat := 9838387132317104376
def w77 : Nat := 9838301035402668714
def w78 : Nat := 14468034567615334600
def w79 : Nat := 9869789184413698296
def w80 : Nat := 18226291996584102912
def w81 : Nat := 13474975696904305408
def w82 : Nat := 13489312229022214656
def w83 : Nat := 4340410370284600380
def w84 : Nat := 263882790727680
def w85 : Nat := 17294102948594384640
def w86 : Nat := 14770906264011328764
def w87 : Nat := 17577817561837401072
def w88 : Nat := 287948901242044416
def w89 : Nat := 3732415143318664140
def w90 : Nat := 14974412466062085324
def w91 : Nat := 18374742559042843392
def w92 : Nat := 3689517697150995660
def w93 : Nat := 14973571339666640844
def w94 : Nat := 14920368394347727872
def w95 : Nat := 12105860519143974912
def w96 : Nat := 18446686903399861248
def w97 : Nat := 17577605424812667648
def w98 : Nat := 18389322083230547712
def w99 : Nat := 14771750482783227084
def w100 : Nat := 17510262536618963712
def w101 : Nat := 18442520853841248000
def w102 : Nat := 14757448035525786828
def w103 : Nat := 3743336746938728688
def w104 : Nat := 17365598692207165440
def w105 : Nat := 3689348595698578176
def w106 : Nat := 18446742978492890880
def w107 : Nat := 18085043209519168250
def w108 : Nat := 723401728380766730
def w109 : Nat := 9982943851654580874
def w110 : Nat := 18378908608601456640
def w111 : Nat := 4543906625191097088
def w112 : Nat := 18162168529976884236
def w113 : Nat := 3674937296789962752
def w114 : Nat := 18226345803934399728
def w115 : Nat := 17578605705516269760
def w116 : Nat := 14700027294882266352
def w117 : Nat := 14770959040569474300
def w118 : Nat := 54308109123907824
def w119 : Nat := 17294087486712115440
def w120 : Nat := 18229445395933298688
def w121 : Nat := 17361640450346250240
def w122 : Nat := 17347865768670265344
def w123 : Nat := 14754073788958179312
def w124 : Nat := 18388477864458649392
def w125 : Nat := 14987923264947342540
def w126 : Nat := 18388250265551646768
def w127 : Nat := 1152654100211371212
def w128 : Nat := 3472275313511104512
def w129 : Nat := 18374950366740541440
def w130 : Nat := 18446518678120772352
def w131 : Nat := 11574427654092267680
def w132 : Nat := 18158738002157816832
def w133 : Nat := 13416428008381659696
def w134 : Nat := 18446476673340607692
def w135 : Nat := 17361429550272098352
def w136 : Nat := 14757170958595522764
def w137 : Nat := 3526319539844284656
def w138 : Nat := 3675217672255110912
def w139 : Nat := 16204198715729174752
def w140 : Nat := 12587190073825341102
def w141 : Nat := 18429010879589711808
def w142 : Nat := 864971504121609984
def w143 : Nat := 17364755143450165452
def w144 : Nat := 4554000141936430848
def w145 : Nat := 9871759028214794376
def w146 : Nat := 9869912329716037880
def w147 : Nat := 9800019708416666112
def w148 : Nat := 18428941610357145792
def w149 : Nat := 18158791861047721212
def w150 : Nat := 18216215848686518220
def w151 : Nat := 18446475848706886668
def w152 : Nat := 17307597460963651632
def w153 : Nat := 18446515585744318512
def w154 : Nat := 18446674533894045888
def w155 : Nat := 14703351238792891404
def w156 : Nat := 13835269164735971328
def w157 : Nat := 5787213827046133840
def w158 : Nat := 12176793295623334140
def w159 : Nat := 1012762419733073422
def w160 : Nat := 4629771061636907072
def w161 : Nat := 5497853135693827148
def w162 : Nat := 6076574518398440532
def w163 : Nat := 47851476196393130
def w164 : Nat := 17207390840222969548
def w165 : Nat := 4326899365240912908
def w166 : Nat := 868349255382531852
def w167 : Nat := 6052930259571987456
def w168 : Nat := 18378077429350272012
def w169 : Nat := 18216198479838769152
def w170 : Nat := 4380943385415662796
def w171 : Nat := 13889382454143287232
def w172 : Nat := 18446463479201071308
def w173 : Nat := 3746767223218188528
def w174 : Nat := 3746714292041220300
def w175 : Nat := 13902613083721826544
def w176 : Nat := 17294100526232829132
def w177 : Nat := 14757183328101338124
def w178 : Nat := 13527593556008217258
def w179 : Nat := 70932776479359228
def w180 : Nat := 1084258154755919628
def w181 : Nat := 57646071807790284
def w182 : Nat := 3038287259199220266
def w183 : Nat := 13310591802206107832
def w184 : Nat := 13892690936171643084
def w185 : Nat := 18161904647186156556
def w186 : Nat := 13258799616205305856
def w187 : Nat := 1085311212017667276
def w188 : Nat := 9800105470323652608
def w189 : Nat := 6196747256691901644
def w190 : Nat := 3689345297163694080
def w191 : Nat := 18158513701785698304
def w192 : Nat := 71209853409623292
def w193 : Nat := 936480493413534732
def w194 : Nat := 3530593616420352048
def w195 : Nat := 13835322972086268144
def w196 : Nat := 1098596834357477376
def w197 : Nat := 1084522862180368332
def w198 : Nat := 8606510212828919664
def w199 : Nat := 67766131451019504
def w200 : Nat := 18216159773593488588
def w201 : Nat := 17348077699536568512
def w202 : Nat := 13889365961468866752
def w203 : Nat := 13489125312045449216
def w204 : Nat := 14920144093975609344
def w205 : Nat := 18432107379212156928
def w206 : Nat := 3688504376926679856
def w207 : Nat := 56075093029632
def w208 : Nat := 17072280789786094828
def w209 : Nat := 17339123139398922400
def w210 : Nat := 10127624197330734220
def w211 : Nat := 6123863036051346684
def w212 : Nat := 17578658482074415296
def w213 : Nat := 57685860384829692
def w214 : Nat := 14699976786066853632
def w215 : Nat := 8608480056630015744
def w216 : Nat := 4957606654151292156
def w217 : Nat := 17510259238084079616
def w218 : Nat := 12250066897999035120
def w219 : Nat := 9867537350239750384
def w220 : Nat := 1139130107186577612
def w221 : Nat := 14757382013288497344
def w222 : Nat := 17348147020308742092
def w223 : Nat := 17351508227355635916
def w224 : Nat := 13902876966512554224
def w225 : Nat := 18442240478376099840
def w226 : Nat := 67779377130163452
def w227 : Nat := 13889313391069151472
def w228 : Nat := 18229723349036891340
def w229 : Nat := 13902823983795978432
def w230 : Nat := 18446739679958006784
def w231 : Nat := 14757184152735059148
def w232 : Nat := 17510051430386381568
def w233 : Nat := 4557374594662468620
def w234 : Nat := 12144141700101089416
def w235 : Nat := 12153113714985830536
def w236 : Nat := 12252616777133591050
def w237 : Nat := 8430867147260982528
def w238 : Nat := 14767528512750406896
def w239 : Nat := 18389266008137518080
def w240 : Nat := 4899991162510656512
def w241 : Nat := 4543850550098067456
def w242 : Nat := 14915938461998386944
def w243 : Nat := 14700026264090115072
def w244 : Nat := 12731870419501494448
def w245 : Nat := 12153149036796881064
def w246 : Nat := 2459565876494606882
def w247 : Nat := 18206079296368868520
def w248 : Nat := 6704836252929907980
def w249 : Nat := 13522827173100698538
def w250 : Nat := 5832250510525092080
def w251 : Nat := 18229498378649874480
def w252 : Nat := 18443365278771576576
def w253 : Nat := 18442465603381939392
def w254 : Nat := 17365810674613076172
def w255 : Nat := 8574861389091309312
def w256 : Nat := 70932570320928972
def w257 : Nat := 18389322289388977968
def w258 : Nat := 8606509731792582400
def w259 : Nat := 3675205508907725808
def w260 : Nat := 18374739260507959296
def w261 : Nat := 1152903912689233920
def w262 : Nat := 9800106501115803888
def w263 : Nat := 4900009854208333056
def w264 : Nat := 8070573679429316608
def w265 : Nat := 8574853692509913088
def w266 : Nat := 13907046108447621312
def w267 : Nat := 18443349816889307376
def w268 : Nat := 13513256877861419912
def w269 : Nat := 18379132960513182732
def w270 : Nat := 18442296759627559728
def w271 : Nat := 1081092385900908492
def w272 : Nat := 18446538245991777484
def w273 : Nat := 17293875349687382016
def w274 : Nat := 3689557434188427504
def w275 : Nat := 3689572896070696704
def w276 : Nat := 4611404544524353536
def w277 : Nat := 14987698088401895424
def w278 : Nat := 18229670778637176060
def w279 : Nat := 13835338433968537344
def w280 : Nat := 17564306556793713600
def w281 : Nat := 9838298827789478056
def w282 : Nat := 9838263652007315626
def w283 : Nat := 18172301783759649840
def w284 : Nat := 9838300889373780616
def w285 : Nat := 9847833655188818056
def w286 : Nat := 17361587673788104704
def w287 : Nat := 9946914504871414282
def w288 : Nat := 17361429344113668096
def w289 : Nat := 18442505391958978800
def w290 : Nat := 52982716575792
def w291 : Nat := 17506321826814554866
def w292 : Nat := 16915778314696714944
def w293 : Nat := 13455272147882261178
def w294 : Nat := 17721934948970067440
def w295 : Nat := 15348501729628968192
def w296 : Nat := 12605204747216924398
def w297 : Nat := 18062524867779689130
def w298 : Nat := 14612714913291487946
def w299 : Nat := 12658122850304700330
def w300 : Nat := 15982393049595305420
def w301 : Nat := 11596945995831746800
def w302 : Nat := 15402545749803718080
def w303 : Nat := 11577242446809702570
def w304 : Nat := 18377781652132396810
def w305 : Nat := 868350080016252876
def w306 : Nat := 17361447760933437632
def w307 : Nat := 4665994128625037552
def w308 : Nat := 868345956847647756
def w309 : Nat := 18389318784695663616
def w310 : Nat := 9856348548114204872
def w311 : Nat := 13326354641423743216
def w312 : Nat := 8574982335370392832
def w313 : Nat := 13474957005206628864
def w314 : Nat := 922389977022397644
def w315 : Nat := 504410854964332288
def w316 : Nat := 130841883735808
def w317 : Nat := 4557430618215890688
def w318 : Nat := 17578660955975578368
def w319 : Nat := 18389305796714557488
def w320 : Nat := 72001295623376076
def w321 : Nat := 67607801776582896
def w322 : Nat := 868082898690641100
def w323 : Nat := 868085372591804172
def w324 : Nat := 17653254006664656124
def w325 : Nat := 12695841072718327856
def w326 : Nat := 18229446478265057532
def w327 : Nat := 18446729784353354496
def w328 : Nat := 936467247734390784
def w329 : Nat := 3472555895134682928
def w330 : Nat := 14771737443262513392
def w331 : Nat := 230528005979701248
def w332 : Nat := 6110352031007659212
def w333 : Nat := 18215934597048041472
def w334 : Nat := 18230514997409074380
def w335 : Nat := 6123845237706867916
def w336 : Nat := 922112900092133580
def w337 : Nat := 14970193588405718976
def w338 : Nat := 9847270842674219176
def w339 : Nat := 4340357387568024588
def w340 : Nat := 287949777415373004
def w341 : Nat := 12320435685142756090
def w342 : Nat := 3526318509052133376
def w343 : Nat := 18226067696211984384
def w344 : Nat := 9838265713591618186
def w345 : Nat := 1098610080036621324
def w346 : Nat := 13902612052929675264
def w347 : Nat := 17361588704580255984
def w348 : Nat := 14119000270653408240
def w349 : Nat := 17577549349719638016
def w350 : Nat := 13889154236760993840
def w351 : Nat := 14699805262252880640
def w352 : Nat := 1081091509727579904
def w353 : Nat := 17307597254805221376
def w354 : Nat := 12249801984416156160
def w355 : Nat := 13835283235048836300
def w356 : Nat := 14754016683072998400
def w357 : Nat := 3688504170768249600
def w358 : Nat := 12288221703838402696
def w359 : Nat := 4543075445939912460
def w360 : Nat := 14699974363705298124
def w361 : Nat := 13511005043687472
def w362 : Nat := 14757394382794312704
def w363 : Nat := 3526583422635012336
def w364 : Nat := 18446727310452191424
def w365 : Nat := 216176080698999552
def w366 : Nat := 216228857257145088
def w367 : Nat := 18229710309516177648
def w368 : Nat := 13835321941294116864
def w369 : Nat := 4539644918120845056
def w370 : Nat := 14754017507706719424
def w371 : Nat := 14916146269696084992
def w372 : Nat := 17307386354731069488
def w373 : Nat := 14703140132560309260
def w374 : Nat := 18216212756310064380
def w375 : Nat := 3617008641903833650
def w376 : Nat := 18301782248761654780
def w377 : Nat := 17076784458133990652
def w378 : Nat := 16782920098433788136
def w379 : Nat := 1446803456761533460
def w380 : Nat := 18386788988828188458
def w381 : Nat := 13901135314323947754
def w382 : Nat := 8102099357864587376
def w383 : Nat := 18396359284067467084
def w384 : Nat := 12898506148373639936
def w385 : Nat := 12442509728149187756
def w386 : Nat := 17050888365133589664
def w387 : Nat := 10342674360942759816
def w388 : Nat := 18431262713763659720
def w389 : Nat := 2233819500556328704
def w390 : Nat := 1075813776603614958
def w391 : Nat := 14482108531202509050
def w392 : Nat := 14846905667382070794
def w393 : Nat := 3396328892856938274
def w394 : Nat := 15875430926332779600
def w395 : Nat := 5711777382218878788
def w396 : Nat := 12541590431802895884
def w397 : Nat := 14177547959176053952
def w398 : Nat := 9277556796665397440
def w399 : Nat := 5479838462302243852
def w400 : Nat := 16928726361196915438
def w401 : Nat := 17940362863843014904
def w402 : Nat := 6845575888801652480
def w403 : Nat := 14178673876263027908
def w404 : Nat := 15924971278159633664
def w405 : Nat := 17651002172490708212
def w406 : Nat := 17197820544983690922
def w407 : Nat := 12288259087233755784
def w408 : Nat := 2314885530818453536
def w409 : Nat := 15046755950319947984
def w410 : Nat := 14902075604643794638
def w411 : Nat := 18082228416801733360
def w412 : Nat := 768438411859724970
def w413 : Nat := 17316604797659443280
def w414 : Nat := 12320347724212513530
def w415 : Nat := 12304110093540063984
def w416 : Nat := 10087931810378909832
def w417 : Nat := 8607354156722910976
def w418 : Nat := 9856401530830780664
def w419 : Nat := 9869841960971843832
def w420 : Nat := 8608353904850568260
def w421 : Nat := 69806859392385272
def w422 : Nat := 4957606447992861900
def w423 : Nat := 4971117453036549372
def w424 : Nat := 6196763972704621568
def w425 : Nat := 4957430526132376780
def w426 : Nat := 6110353130519287244
def w427 : Nat := 18212768828193030336
def w428 : Nat := 6326528111706658764
def w429 : Nat := 12379458371278646220
def w430 : Nat := 6340862444801311948
def w431 : Nat := 8589302374813881600
def w432 : Nat := 13489310029998958592
def w433 : Nat := 8589301275302253568
def w434 : Nat := 6340882459348915968
def w435 : Nat := 12177636638221903872
def w436 : Nat := 6340880260325659904
def w437 : Nat := 4971767573646361668
def w438 : Nat := 6124706378649916416
def w439 : Nat := 6340879160814031872
def w440 : Nat := 5187940355810477124
def w441 : Nat := 12250065867206883840
def w442 : Nat := 13258800406479288504
def w443 : Nat := 13402917003337972224
def w444 : Nat := 13326300834073446400
def w445 : Nat := 8429688247457432780
def w446 : Nat := 13489327828343437360
def w447 : Nat := 18227177034725191920
def w448 : Nat := 3513072623749755120
def w449 : Nat := 9839389697943308492
def w450 : Nat := 13329679409968089292
def w451 : Nat := 13402918102849600256
def w452 : Nat := 8632368922433967564
def w453 : Nat := 13532378776642300620
def w454 : Nat := 13478053272900839946
def w455 : Nat := 9867574733635103472
def w456 : Nat := 4967564879426770416
def w457 : Nat := 4968672104816067828
def w458 : Nat := 9800038400114342656
def w459 : Nat := 10376012068900765696
def w460 : Nat := 17942059444644806656
def w461 : Nat := 9291190947011424496
def w462 : Nat := 17361518335836061936
def w463 : Nat := 8588495539437336368
def w464 : Nat := 8358808453694649344
def w465 : Nat := 13328606475597691128
def w466 : Nat := 8377949044173206596
def w467 : Nat := 8101975731525910528
def w468 : Nat := 18413248521408413688
def w469 : Nat := 17652984643495657472
def w470 : Nat := 12695647352513363968
def w471 : Nat := 5750815250514378752
def w472 : Nat := 8646705454551876812
def w473 : Nat := 17639743001620968652
def w474 : Nat := 17653060286459692236
def w475 : Nat := 13489319032250413104
def w476 : Nat := 5750890893478413516
def w477 : Nat := 13489330027366693424
def w478 : Nat := 4957430732290807036
def w479 : Nat := 5030314952931361996
def w480 : Nat := 4957431625644004812
def w481 : Nat := 4611405575316504816
def w482 : Nat := 4323521613979991040
def w483 : Nat := 18391855615719571260
def w484 : Nat := 16888756304609340
def w485 : Nat := 14051445245434970880
def w486 : Nat := 4340344141888880640
def w487 : Nat := 14106118461138862080
def w488 : Nat := 17564250481700683968
def w489 : Nat := 4543019370846882828
def w490 : Nat := 18158791654889290956
def w491 : Nat := 12393812349553715882
def w492 : Nat := 12105863448311671466
def w493 : Nat := 12105861240698480808
def w494 : Nat := 6052930620349240404
def w495 : Nat := 17578449849742996224
def w496 : Nat := 12108112353317922824
def w497 : Nat := 6054056176658961412
def w498 : Nat := 17509995355293351936
def w499 : Nat := 4923916827594409028
def w500 : Nat := 14929660573274656560
def w501 : Nat := 3516239062619664588
def w502 : Nat := 14974240272233214000
def w503 : Nat := 18172248801043074048
def w504 : Nat := 4611457527240929328
def w505 : Nat := 14920355200208191488
def w506 : Nat := 3526599915309432816
def w507 : Nat := 3512861311358742720
def w508 : Nat := 17581195313098322940
def w509 : Nat := 219553831959921420
def w510 : Nat := 13848780169779658800
def w511 : Nat := 3732358192052305920
def w512 : Nat := 14714104410975436800
def w513 : Nat := 12150861331056068608
def w514 : Nat := 6075430665528034304
def w515 : Nat := 6076556857492915268
def w516 : Nat := 9799984566994242058
def w517 : Nat := 9800018196588177568
def w518 : Nat := 9946912262898485248
def w519 : Nat := 4973456131449242624
def w520 : Nat := 14767581289308552432
def w521 : Nat := 18226293027376254192
def w522 : Nat := 17348143721773857996
def w523 : Nat := 3732359068225634508
def w524 : Nat := 13902880265047438320
def w525 : Nat := 17577761486744371440
def w526 : Nat := 4543863795777211404
def w527 : Nat := 13902893459186974704
def w528 : Nat := 14771581381330809600
def w529 : Nat := 4611460619617383168
def w530 : Nat := 17581827549464310528
def w531 : Nat := 3742759503334011888
def w532 : Nat := 17577606455604818928
def w533 : Nat := 17578671933911989500
def w534 : Nat := 18389322959403876300
def w535 : Nat := 17578446757366542384
def w536 : Nat := 18389097782858429184
def w537 : Nat := 17578394805442117872
def w538 : Nat := 13889102284836569328
def w539 : Nat := 18389058200439820032
def w540 : Nat := 14699765679834271488
def w541 : Nat := 14767584587843436528
def w542 : Nat := 6148820867675914240
def w543 : Nat := 4611418614837218508
def w544 : Nat := 9836049192638786208
def w545 : Nat := 4918024596319393104
def w546 : Nat := 13545608298119277306
def w547 : Nat := 9802271551180548618
def w548 : Nat := 4611457321082499072
def w549 : Nat := 6269106340270987008
def w550 : Nat := 922390183180827900
def w551 : Nat := 922393275557281740
def w552 : Nat := 14703405046143188220
def w553 : Nat := 18162115753418738700
def w554 : Nat := 935848205507939580
def w555 : Nat := 14703404015351036940
def w556 : Nat := 13892760205404209100
def w557 : Nat := 6269141524643084032
def w558 : Nat := 8574949350021551872
def w559 : Nat := 4957553671434716364
def w560 : Nat := 8430869346284238592
def w561 : Nat := 8574947150998295808
def w562 : Nat := 18428729679490842624
def w563 : Nat := 4539628425446424576
def w564 : Nat := 4539908800911572736
def w565 : Nat := 18374897590182395904
def w566 : Nat := 3529750067663352060
def w567 : Nat := 3472553472773127420
def w568 : Nat := 277076930264064
def w569 : Nat := 216453157629263616
def w570 : Nat := 18229722472863562752
def w571 : Nat := 9991951188350372522
def w572 : Nat := 18388197282835070976
def w573 : Nat := 14915921969323966464
def w574 : Nat := 9944099712153979392
def w575 : Nat := 14916202344789114624
def w576 : Nat := 3459044890090995456
def w577 : Nat := 13563781601833008
def w578 : Nat := 3472328090069250048
def w579 : Nat := 14974414888423640832
def w580 : Nat := 3472275519669534768
def w581 : Nat := 3458817497342423088
def w582 : Nat := 18446516410378039536
def w583 : Nat := 864915429028580352
def w584 : Nat := 3675218548428439500
def w585 : Nat := 18432163454305186560
def w586 : Nat := 264707424448704
def w587 : Nat := 18432372086636605632
def w588 : Nat := 18432123923426184972
def w589 : Nat := 13775712468136176
def w590 : Nat := 18446726691976900656
def w591 : Nat := 1139129231013249024
def w592 : Nat := 18446674740052476144
def w593 : Nat := 3459029428208726256
def w594 : Nat := 3674990073348108288
def w595 : Nat := 3674940595324846848
def w596 : Nat := 3458820589718876928
def w597 : Nat := 18158777584576425984
def w598 : Nat := 9982802564410378762
def w599 : Nat := 3459028397416574976
def w600 : Nat := 17348129651460993024
def w601 : Nat := 17577830755976937456
def w602 : Nat := 922112023918804992
def w603 : Nat := 3688729501932519408
def w604 : Nat := 14770681912099602672
def w605 : Nat := 14973359357260730112
def w606 : Nat := 17294033679361818624
def w607 : Nat := 1080933180053143296
def w608 : Nat := 12249940522881288192
def w609 : Nat := 18226349102469283824
def w610 : Nat := 922337200464252108
def w611 : Nat := 14757381188654776320
def w612 : Nat := 9838826464521914506
def w613 : Nat := 18445843354642861260
def w614 : Nat := 18433176980687932620
def w615 : Nat := 9982380893111093896
def w616 : Nat := 14973624116224786380
def w617 : Nat := 3675006566022528768
def w618 : Nat := 18432385332315749580
def w619 : Nat := 57421977594102012
def w620 : Nat := 3675204478115574528
def w621 : Nat := 18432335854292488140
def w622 : Nat := 9982941644041390216
def w623 : Nat := 58266196366000332
def w624 : Nat := 4539684500539454208
def w625 : Nat := 1084254856221035532
def w626 : Nat := 14754004313567183040
def w627 : Nat := 3688501078391795760
def w628 : Nat := 3472329120861401328
def w629 : Nat := 17578661986767729648
def w630 : Nat := 3472539402460262448
def w631 : Nat := 868293180289502220
def w632 : Nat := 868926498987248652
def w633 : Nat := 3526371491768709168
def w634 : Nat := 922125269597948940
def w635 : Nat := 13889101254044418048
def w636 : Nat := 14699749187159851008
def w637 : Nat := 18432387754677305088
def w638 : Nat := 13889326430589865164
def w639 : Nat := 18446744069414584320

def s0_T : Nat := 13744632839234567870
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,128]
def s0_QM : List Nat := [1,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w29,w107]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w1,w107],[w29,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w4,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w9,w1],[w4,w9],[w19,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w1,w291]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w68,w0],[w108,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 16782920098433788136
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,128]
def s3_QM : List Nat := [1,2,4,16]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 1736164148113840152
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,16]
def s4_QM : List Nat := [1,2,4,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s4_d_2 : List (List Nat) := [[w5,w68,w0],[w4,w1,w291],[w4,w244,w1],[w4,w208,w0],[w182,w1,w0],[w245,w1,w0],[w375,w4,w0],[w108,w157,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 8 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w5,w4,w1,w0],[w4,w1,w68,w0],[w246,w4,w1,w0],[w131,w4,w1,w0],[w4,w1,w0,w107],[w108,w4,w1,w0],[w17,w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 8) (nx := s4_x_2) (decHints s4_P 10 [581519483136]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 7 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 7) (nx := s4_x_3) (decHints s4_P 12 [451118976617130256]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 1880844493789993498
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16]
def s5_QM : List Nat := [1,4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w4,w244],[w52,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w4,w68,w0],[w29,w4,w0],[w4,w9,w0],[w17,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 13684396275081461224
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,3,[1,3,0],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (18374966859414961920,5,[1,2,0],true) := mkSlice (w := 8) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (3689348814741910323,3,[2,3,0],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[3,1,2],false),(17361641481138401520,4,[0,1,3],false),(1085102592571150095,3,[1,3,0],false),(18374966859414961920,5,[1,2,0],true),(71777214294589695,4,[0,1,2],false),(14757395258967641292,4,[0,2,3],false),(3689348814741910323,3,[2,3,0],false)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(3,1,2)]),(0,[(2,1,2)]),(1,[(3,0,2)]),(2,[]),(3,[]),(4,[]),(1,[]),(5,[(1,0,1)]),(5,[]),(5,[(1,0,2)]),(1,[(1,0,2)]),(6,[]),(1,[(3,0,1)]),(3,[(1,0,2)]),(5,[(3,0,2)]),(1,[(1,0,1)]),(3,[(2,0,2)]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(1,0,1)]),(3,[(0,0,2)]),(5,[(3,0,1)]),(3,[(2,1,2)]),(3,[(3,1,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[3,5,6,7,8,10,11,12,13,15],[0,1,2,4,9,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128,256,1024,2048,4096,8192,32768]
def s7_QM : List Nat := [1,2,4,16,512,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 26 26 63 10 6 64 18300341342965825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,10,8,6,7,13,0,4,3,5,11,16,12,19,9,28],[15,20,26,39,18,27,40,36,14,21,33,45,2,34,31,37],[50,29,30,32,69,78,38,43,51,55,57,59,60,87,76,35],[77,41,42,44,46,49,98,95,79,62,70,71,80,72,47,90],[52,53,56,96,61,63,65,67,17,74,75,81,22,117,54,58],[100,64,66,48,68,73,85,86,89,92,97,102,104,108,114,115],[124,126,127,147,162,82,84,88,91,94,101,103,105,99,216,110],[106,113,116,119,120,121,122,111,123,125,129,131,142,24,135,25],[137,141,145,148,150,151,154,158,159,161,164,168,170,171,173,176],[182,183,140,193,196,93,186,209,217,219,221,112,220,118,190,165],[128,130,132,133,23,194,134,177,178,109,138,139,143,144,83,157]]
def s7_d_2 : List (List Nat) := [[w23,w52,w16],[w23,w78,w209],[w23,w9,w247],[w158,w52,w2],[w23,w52,w376],[w23,w52,w377],[w23,w158,w52],[w23,w378,w16],[w379,w23,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [486]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 9 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w23,w68,w107,w16],[w23,w78,w68,w0],[w23,w1,w52,w0],[w29,w107,w16,w42],[w19,w4,w139,w42],[w23,w78,w0,w42],[w4,w78,w209,w42],[w159,w23,w1,w42],[w69,w4,w139,w2],[w23,w69,w4,w139],[w19,w23,w4,w139],[w23,w78,w52,w0],[w4,w78,w209,w2],[w160,w4,w16,w42],[w160,w23,w4,w16],[w29,w157,w23,w16],[w4,w292,w16,w2],[w8,w52,w16,w2],[w4,w52,w16,w42],[w23,w9,w16,w42],[w83,w4,w9,w42],[w4,w9,w247,w42],[w19,w293,w0,w42],[w140,w1,w209,w42],[w23,w52,w16,w2],[w158,w4,w9,w2],[w248,w1,w0,w42],[w23,w1,w52,w294],[w23,w69,w52,w0],[w23,w4,w52,w16],[w19,w23,w52,w0],[w23,w9,w52,w16],[w23,w1,w52,w16],[w23,w52,w16],[w182,w23,w9,w16],[w23,w158,w4,w9],[w83,w23,w4,w9],[w4,w9,w295,w16],[w4,w9,w16,w380],[w4,w9,w247,w2],[w4,w381,w16,w2],[w296,w1,w0,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 9) (nx := s7_x_2) (decHints s7_P 52 [7690659547133771899,7384610485212457758,14323254533678216827,18115949156055280567,21223376722537574]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 42 = s7_d_3.length := rfl
def s7_d_4_0 : List (List Nat) := [[w161,w4,w0,w2,w36],[w25,w382,w4,w1,w2],[w161,w4,w0,w2,w383],[w161,w4,w384,w0,w2],[w4,w385,w1,w2],[w4,w1,w386,w0,w2],[w5,w1,w0,w297,w2],[w387,w4,w1,w0,w2],[w23,w1,w68,w0,w107],[w4,w78,w68,w0,w2],[w4,w1,w52,w0,w2],[w210,w4,w68,w0,w2],[w29,w1,w0,w107,w42],[w19,w4,w68,w0,w42],[w4,w78,w1,w0,w42],[w4,w78,w0,w42],[w159,w4,w1,w42],[w69,w4,w68,w0,w2],[w23,w4,w78,w0,w2],[w159,w23,w4,w1,w2],[w23,w69,w4,w68,w0],[w19,w23,w4,w68,w0],[w23,w4,w78,w1,w0],[w23,w4,w78,w0],[w159,w23,w4,w1],[w4,w298,w1,w2],[w19,w4,w139,w2],[w4,w78,w0,w2,w36],[w25,w4,w1,w139,w2],[w4,w78,w52,w0,w2],[w4,w78,w0,w2,w42],[w4,w78,w0,w2,w388],[w389,w4,w1,w139,w2],[w159,w4,w1,w2,w42],[w34,w4,w68,w0,w2],[w390,w4,w1,w0,w2],[w299,w1,w68,w0,w2],[w4,w391,w1,w0,w2],[w4,w9,w298,w1,w2],[w4,w1,w392,w0,w2],[w393,w4,w1,w0,w2],[w108,w249,w1,w0,w2],[w108,w4,w37,w1,w2],[w160,w4,w1,w0,w42],[w160,w23,w4,w1,w0],[w160,w4,w16,w2],[w210,w4,w1,w0,w42],[w23,w210,w4,w1,w0],[w29,w157,w23,w1,w0],[w29,w157,w4,w16,w2],[w29,w4,w0,w16,w42],[w19,w29,w4,w0,w42],[w29,w23,w4,w300,w0],[w29,w23,w69,w4,w0],[w29,w23,w4,w0,w16],[w19,w29,w23,w4,w0],[w29,w4,w183,w0,w2],[w4,w1,w394,w0,w2],[w29,w1,w0,w297,w2],[w395,w4,w1,w0,w2],[w15,w4,w0,w16,w2],[w23,w4,w9,w1,w0],[w4,w1,w292,w0,w2],[w8,w1,w52,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 42) (nx := s7_x_3) (decHints s7_P 159 [11289252338250846952,12205101493948296011,7359147531429087852,12142181477455455175,5552854529581698999,14611654571395430496,12427531947621078883,8940039033237235963,1872138189882674379,13496033979692945954,124896539638977461,13963611683966867208,9225291559537737734,57503897375953157]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w8,w4,w9,w16,w2],[w211,w4,w1,w0,w2],[w162,w8,w1,w0,w2],[w4,w396,w1,w0,w2],[w4,w1,w52,w0,w42],[w4,w9,w16,w42],[w162,w4,w1,w0,w42],[w4,w140,w1,w0,w42],[w140,w1,w0,w42],[w19,w301,w4,w1,w2],[w4,w1,w302,w0,w2],[w23,w1,w52,w0,w2],[w23,w4,w9,w16,w2],[w158,w4,w1,w0,w2],[w162,w23,w1,w0,w2],[w248,w4,w1,w0,w2],[w23,w4,w9,w1,w294],[w23,w4,w397,w1,w0],[w23,w398,w4,w1,w0],[w399,w23,w4,w1,w0],[w23,w69,w4,w9,w0],[w19,w23,w301,w4,w1],[w23,w4,w1,w302,w0],[w23,w4,w1,w52,w0],[w23,w9,w1,w52,w0],[w23,w1,w52,w0],[w182,w23,w9,w1,w0],[w23,w4,w9,w16],[w23,w158,w4,w1,w0],[w162,w23,w4,w1,w0],[w162,w23,w1,w0],[w23,w248,w4,w1,w0],[w23,w4,w140,w1,w0],[w4,w9,w52,w16,w2],[w4,w52,w16,w2],[w4,w9,w1,w295,w0],[w182,w4,w9,w16,w2],[w57,w4,w9,w16,w2],[w4,w9,w16,w2,w42],[w163,w4,w9,w16,w2],[w83,w4,w9,w2],[w4,w9,w16,w2,w141],[w140,w1,w0,w2,w42],[w163,w140,w1,w0,w2],[w4,w296,w1,w0,w2],[w4,w1,w400,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 42) (nx := s7_x_3) (decHints s7_P 156 [10189629776529749373,9773672838350726795,124645101053156126,4449570063225271747,4900767104673058563,8139953350453178871,17730446547769871312,8138238856885849216,10445994615067041213,15525727311424781548,6276699511235489918,10217557302862507974,1097536233636977900,14203625414096675770,11317940199326068976,318587549140461]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4 : List (List Nat) := (s7_d_4_0 ++ s7_d_4_1)
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append s7_l_4_0 s7_l_4_1)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 110 = s7_d_4.length := by decide +kernel
def s7_d_5_0 : List (List Nat) := [[w29,w4,w1,w0,w2],[w4,w1,w401,w2],[w161,w4,w1,w0,w2],[w161,w4,w0,w2],[w402,w4,w1,w0],[w5,w4,w9,w0,w2],[w19,w131,w4,w1,w2],[w5,w4,w1,w6,w0,w2],[w25,w5,w4,w1,w0,w2],[w4,w1,w68,w0,w107,w2],[w29,w4,w1,w0,w107,w2],[w4,w1,w68,w0,w42],[w23,w4,w1,w68,w0,w2],[w23,w4,w1,w68,w0],[w19,w4,w68,w0,w2],[w4,w78,w1,w0,w2],[w4,w78,w0,w2],[w159,w4,w1,w2],[w4,w10,w1,w0,w107,w2],[w25,w4,w1,w68,w0,w2],[w4,w403,w1,w0,w2],[w4,w1,w404,w0],[w108,w4,w9,w1,w2],[w108,w4,w10,w1,w0,w2],[w108,w14,w4,w1,w0,w2],[w160,w4,w1,w0,w2],[w29,w4,w1,w0,w405,w2],[w29,w4,w244,w1,w0,w2],[w210,w4,w1,w0,w2],[w29,w4,w81,w1,w0,w2],[w29,w157,w4,w1,w0,w2],[w29,w4,w1,w0,w42],[w29,w23,w4,w1,w0,w2],[w29,w23,w4,w1,w0],[w29,w4,w0,w16,w2],[w19,w29,w4,w0,w2],[w29,w4,w1,w6,w0,w2],[w25,w29,w4,w1,w0,w2],[w15,w4,w1,w0,w2],[w23,w4,w1,w0],[w8,w4,w9,w1,w0,w2],[w8,w4,w1,w0,w16,w2],[w19,w8,w4,w1,w0,w2],[w4,w9,w1,w0,w42],[w4,w1,w0,w16,w42],[w19,w4,w1,w0,w42],[w69,w4,w1,w0,w2],[w23,w4,w9,w1,w0,w2],[w23,w4,w1,w0,w16,w2],[w19,w23,w4,w1,w0,w2],[w23,w4,w1,w300,w0],[w23,w69,w4,w1,w0],[w23,w4,w9,w1,w0],[w23,w4,w1,w0,w16],[w19,w23,w4,w1,w0],[w4,w9,w1,w52,w0,w2],[w4,w1,w52,w0,w2],[w182,w4,w9,w1,w0,w2],[w57,w4,w9,w1,w0,w2],[w4,w9,w16,w2],[w162,w4,w1,w0,w2],[w4,w140,w1,w0,w2],[w4,w9,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 110) (nx := s7_x_4) (decHints s7_P 1054 [16145478557192486913,2573027993586631953,4468753119174713374,5899808925168524725,15823362571671803355,10799735536213822905,6134506677125323127,2917349668665251173,454587482153427602,2670687012138531108,12859168150057141163,15833550273528336924,409973735112572949,12272191312603351968,3804437996034838970,6576157110071308337,12685265774781780144,14191039303034864320,15055534335028067663,1373469827956598001,6218720173450416377,1513211751802321702,6986651966405493556,17734654324845704437,6426405954842422640,1288625522716571132,2441333681899493406,1301207494070255967,4693340013102839281,1288082283911324723,2390784814339974238,3750107616582705681,2243004769457430276,7594550239752997721,1554398623743475100,382843373219028000,17907803344827601173,1303040272415465248,11240996700087603602,45206640783203099,5312477156955130816,12984803192716083507,12396639970465218560,2238568355181146333,6852842100010602768,5859481344868941239,9895905783115173888,12895028799189507547,5765452176321094928,4925846306216429858,51636183655924531,17384159346162994223,2235987668524987073,3388766316435357950,12011578162269297678,13410537834003247802,1083691163442848226,13432864041164532600,12807075290049065790,7724636445661573121,12806726296516713867,3821623504050259638,5503209705785000003,17508065799663731781,284030254420542128,4549817874325902064,5352161191436436513,4828715048185891652,810849682020054004,17600123437122327028,6864609369223296802,3743106194089358015,3672191821562508351,13218600355731801135,8425085962318475488,505370114570004212,8223415385537920775,12965942096706367671,18176377148224493319,10760630817957879600,2437556958930203439,16356264153307240022,144937778196706879,8015229713323717558,1237562129847288084,7131238445504262834,7130658172413605187,15379582660106060021,5865640692762539004,2306142343053398095,9294900912118248450,2487484706297411647,6575122397193564658,17456853759820858624,2509264279665684630,19864562647313]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w4,w1,w406,w0,w2],[w34,w4,w1,w0,w2],[w4,w299,w1,w0,w2],[w4,w184,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 110) (nx := s7_x_4) (decHints s7_P 100 [4919536797078209621,3700579155123569411,2526858316948111683,15142308474053055027,1248697922193901310,2469154786876863237,1307217994082956528,4682121691443]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5 : List (List Nat) := (s7_d_5_0 ++ s7_d_5_1)
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append s7_l_5_0 s7_l_5_1)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 67 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := [[w5,w4,w1,w0,w2],[w4,w1,w68,w0,w2],[w108,w4,w1,w0,w2],[w29,w4,w1,w0,w2],[w8,w4,w1,w0,w2],[w4,w1,w0,w42],[w23,w4,w1,w0,w2],[w23,w4,w1,w0],[w4,w9,w1,w0,w2],[w4,w1,w0,w16,w2],[w19,w4,w1,w0,w2],[w4,w10,w1,w0,w2],[w25,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 67) (nx := s7_x_5) (decHints s7_P 516 [14780262787200824032,17434560264474069007,5926478809308987648,1153696793750384977,17738215329960192,12817526051982822491,14709286239990664731,13095411159558865169,144287811422257349,2873352585818944286,17604479813448311776,15875188759795489860,11188529126483240207,14627973137695687507,5824314370765648112,11235659825718186449,17293840162148192155,17510845204987379809,18162861098858307760,17364759487494442897,18435981714381795346,17587704729465483008,217025952203686944,280331570253000892,3553323604993242339,15290622532901940788,626044277531893059,1143259421360779277,252099256352342769,3159649174706478533,2246060549584028146,3833324493118515914,1518032697066343215,3399691958315723029,16987855004785250327,1954317175465438205,2383269604729426590,1232912221103861024,1103869083661775394,12686476949898562601,5859779128375374070,1532355073001397793,4819964284921782097,3545598729203761971,3395751378212295957,4476332980819730989,16330318464007549470,208048366647782961]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 13 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 13) (nx := s7_x_6) (decHints s7_P 26 [9028516085488266107,14649414621806707580,52973769545960621]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 1925318218725464760
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(71777214294589695,3,[0,2,1],false),(17361641481138401520,3,[3,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(1,0,1)]),(1,[]),(0,[]),(2,[]),(2,[(1,0,1)]),(3,[]),(0,[(2,1,2)]),(2,[(3,1,2)]),(4,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,128,512,2048,4096]
def s8_QM : List Nat := [1,2,4,64,256,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,4,3,6,9,0,1,10,12,5,13,11,7,8,17,18],[20,14,15,16,19,29,30,31,32,34,36,37,21,22,23,24],[25,26,27,28,33,35,38,39,40,41,42,43,44]]
def s8_d_3 : List (List Nat) := [[w250,w4,w164,w0],[w8,w407,w164,w0],[w245,w8,w1,w0],[w109,w8,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [5]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 4 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w408,w4,w1,w0,w2],[w4,w1,w409,w0,w2],[w246,w17,w4,w0,w2],[w131,w4,w208,w0,w2],[w4,w1,w208,w0,w2],[w4,w208,w0,w2],[w161,w131,w4,w0,w2],[w131,w4,w1,w16,w2],[w17,w131,w4,w1,w2],[w4,w1,w410,w0,w2],[w108,w17,w4,w1,w2],[w4,w1,w164,w0,w2],[w4,w164,w0,w2],[w250,w4,w1,w0,w2],[w8,w4,w1,w164,w0],[w8,w4,w164,w0],[w15,w8,w4,w0],[w8,w4,w1,w0,w411],[w250,w8,w4,w1,w0],[w8,w4,w1,w0,w16],[w17,w8,w4,w1,w0],[w163,w4,w1,w0,w16],[w163,w17,w4,w1,w0],[w245,w4,w1,w0,w2],[w4,w1,w6,w16,w2],[w109,w4,w1,w0,w2],[w17,w4,w1,w6,w2],[w25,w17,w4,w1,w2],[w75,w4,w1,w0,w2],[w4,w37,w1,w0,w2],[w412,w4,w1,w0,w2],[w4,w1,w0,w21,w2],[w303,w4,w1,w0,w2],[w4,w1,w93,w0,w2],[w4,w93,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 4) (nx := s8_x_3) (decHints s8_P 64 [10617523184295371270,8310147371364291411,601003720654935307,3472328238287054240,279219]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 35 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w246,w4,w1,w0,w2],[w131,w4,w1,w0,w2],[w108,w4,w1,w0,w2],[w8,w4,w1,w0,w2],[w8,w4,w1,w0],[w163,w4,w1,w0],[w4,w1,w0,w16,w2],[w17,w4,w1,w0,w2],[w14,w4,w1,w0,w2],[w4,w1,w6,w0,w2],[w25,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 35) (nx := s8_x_4) (decHints s8_P 234 [16150771589561384962,2489214845742762018,5420926593653609216,16159778854549434884,2464361920711449410,1369395416810112067,6006759772319191857,12346020590060553068,14635394793413348277,12322985218803161883,1239874329806774987,9381300536154521716,12838392833299405643,3225777045271228623,1372964778944831794,16231275559084306114,2612598868604355649,4807117469991186]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 11 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 11) (nx := s8_x_5) (decHints s8_P 26 [8867706003379652354,1268690325739834144,91]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 12460524401540771052
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s9_QM : List Nat := [1,2,16,256,512,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 3327647950551526958
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32]
def s10_QM : List Nat := [1,16,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2 : List (List Nat) := [[w4,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 10085965265112697848
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,3,[2,1,0],true),(1085102592571150095,3,[0,3,1],false)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(1,[]),(2,[]),(0,[(3,0,1)]),(0,[(0,1,2)]),(3,[]),(0,[(3,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,64,128,256,512,2048,32768]
def s11_QM : List Nat := [1,2,4,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 8 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,6,3,8,9,2,0,4,5,7,10,11,12]]
def s11_d_2 : List (List Nat) := [[w5,w0,w100],[w5,w114,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w4,w1,w0,w100],[w4,w1,w114,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 2 [67]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w4,w1,w0,w16,w2],[w19,w4,w1,w0,w2],[w4,w10,w1,w0,w2],[w14,w4,w1,w0,w2],[w25,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 13 [440153758967046]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 5 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 5) (nx := s11_x_4) (decHints s11_P 17 [802380993127273184,110881]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 1781200831592798392
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,2048,4096]
def s12_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [45024]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 10374762997921517562
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(3,0,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,32768]
def s13_QM : List Nat := [1,4,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,8,6,11,7,9,15,2,3,4,5,13,14,16,10],[12,19]]
def s13_d_2 : List (List Nat) := [[w5,w0,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w4,w1,w0,w304],[w4,w1,w413,w2],[w4,w1,w6,w48],[w414,w1,w0,w2],[w303,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 1 [3]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 5 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w131,w4,w1,w0,w2],[w4,w1,w0,w107,w2],[w163,w4,w1,w0,w2],[w157,w4,w1,w0,w2],[w4,w1,w6,w0,w2],[w4,w1,w0,w2,w48],[w22,w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 24 [49568543998515216,392302625]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 7 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 7) (nx := s13_x_4) (decHints s13_P 22 [4261163594654159328,483490769544418016]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 9867537350239750384
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,64,128,2048,32768]
def s14_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 16764905425042204840
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s15_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w4,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [992]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 10084677496478103744
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (1229782938247303441,4,[4,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (12297641735351828480,5,[2,3,1],true) := mkSlice (w := 17) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (6124988953138320640,4,[2,1,4],false) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (23925738098196565,3,[2,4,1],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (6148820867675914240,3,[3,1,2],true) := mkSlice (w := 16) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (2459565876494606882,4,[4,2,3],false) := mkSlice (w := 1) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (12297829382473034410,8,[1,2,3,4],false) := mkSlice (w := 1) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (723401728380766730,3,[3,4,1],false) := mkSlice (w := 1) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (6148914691236517205,7,[2,1,4,3],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (18374686483949813760,3,[2,1,0],true) := mkSlice (w := 24) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,3,4,1],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_20 : SliceProp true s16_R s16_T (1080880403494997760,3,[0,4,1],false) := mkSlice (w := 8) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_21 : SliceProp true s16_R s16_T (47851476196393130,3,[2,4,1],false) := mkSlice (w := 1) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_22 : SliceProp true s16_R s16_T (281470681808895,5,[2,1,3,0],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(11574427654092267680,4,[1,3,4],false),(1229782938247303441,4,[4,2,3],false),(5787213827046133840,4,[1,3,4],false),(187647121205930,4,[1,2,3],false),(12297641735351828480,5,[2,3,1],true),(6124988953138320640,4,[2,1,4],false),(23925738098196565,3,[2,4,1],false),(6148820867675914240,3,[3,1,2],true),(14757170082422194176,3,[0,2,3],false),(2459565876494606882,4,[4,2,3],false),(12297829382473034410,8,[1,2,3,4],false),(723401728380766730,3,[3,4,1],false),(6148914691236517205,7,[2,1,4,3],false),(14757395258967641292,4,[0,2,3,4],false),(12249977906276641280,4,[1,2,4],false),(18374966859414961920,6,[0,1,2,4],false),(18374686483949813760,3,[2,1,0],true),(18446462603027742720,6,[3,2,1,0],true),(17361641481138401520,6,[1,0,3,4],false),(1085102592571150095,4,[0,3,4,1],false),(1080880403494997760,3,[0,4,1],false),(47851476196393130,3,[2,4,1],false),(281470681808895,5,[2,1,3,0],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,0,1)]),(1,[(0,1,2)]),(2,[(1,0,2)]),(3,[]),(1,[(2,1,2)]),(4,[(3,0,2)]),(1,[]),(5,[(3,0,1),(3,3,2)]),(6,[]),(7,[]),(8,[]),(2,[]),(0,[]),(9,[(0,1,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(5,[(3,1,2)]),(5,[(0,1,2),(1,3,0)]),(10,[(0,1,2),(1,4,0)]),(10,[]),(5,[(1,0,1)]),(5,[]),(11,[]),(2,[(1,0,1)]),(12,[(3,1,2),(3,2,3)]),(4,[]),(12,[(3,1,2),(0,2,3)]),(12,[]),(1,[(3,1,2)]),(12,[(0,0,2),(1,4,1)]),(4,[(2,1,2)]),(5,[(3,0,1)]),(5,[(0,1,2)]),(12,[(2,0,3),(1,1,2)]),(12,[(2,0,3),(3,1,2)]),(2,[(2,0,2)]),(13,[]),(14,[]),(2,[(2,0,1)]),(4,[(1,0,2)]),(4,[(3,0,1)]),(4,[(2,0,1)]),(10,[(0,1,2),(3,0,3)]),(12,[(0,2,3),(3,4,0)]),(4,[(3,1,2)]),(12,[(2,0,1),(3,1,2)]),(12,[(0,0,3),(1,4,1)]),(12,[(0,2,3),(1,4,1)]),(12,[(3,1,2),(0,0,3)]),(12,[(3,1,2),(0,0,2)]),(12,[(0,0,3),(1,1,2)]),(12,[(1,1,2),(0,0,2)]),(12,[(1,1,2),(0,2,3)]),(12,[(0,0,2),(2,4,1)]),(15,[]),(15,[(3,2,3)]),(15,[(1,1,2)]),(4,[(1,0,2),(0,3,1)]),(16,[]),(9,[]),(14,[(3,0,2)]),(15,[(0,1,3),(1,4,2)]),(4,[(0,0,1)]),(12,[(3,1,2),(2,0,2)]),(10,[(1,1,2),(3,0,3)]),(15,[(2,1,2),(3,4,3)]),(15,[(2,1,2)]),(17,[]),(9,[(2,1,2)]),(18,[]),(19,[]),(20,[]),(18,[(2,0,2),(3,4,3)]),(21,[]),(22,[]),(0,[(3,0,1)]),(17,[(3,1,2)]),(10,[(3,0,2)]),(12,[(0,0,3)]),(12,[(3,2,3)]),(12,[(0,2,3)]),(12,[(2,0,1)]),(10,[(3,0,2),(1,0,1)]),(10,[(0,1,2),(2,4,0)]),(12,[(3,1,2)]),(12,[(1,1,2)]),(12,[(2,0,3)]),(12,[(2,0,2)]),(12,[(0,0,2)]),(10,[(3,0,2),(3,4,1)]),(10,[(3,0,3),(3,4,1)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(10,[(3,0,3),(1,0,1)]),(10,[(0,1,3),(1,4,0)]),(10,[(0,2,3),(3,0,1)]),(10,[(3,2,3),(3,0,1)]),(10,[(3,0,3)]),(12,[(2,0,1),(3,4,2)]),(10,[(3,0,1),(3,0,3)]),(10,[(1,0,1),(0,2,3)]),(10,[(3,2,3),(1,0,1)]),(10,[(0,1,3),(3,0,2)]),(10,[(3,1,3),(3,0,2)]),(10,[(2,1,2),(1,4,0)]),(12,[(3,1,3),(3,4,0)]),(10,[(0,2,3),(1,4,0)]),(12,[(3,1,3),(3,4,2)]),(10,[(3,0,2),(3,4,3)]),(10,[(0,1,3),(1,0,2)]),(10,[(3,1,3),(1,0,2)]),(10,[(2,1,2),(3,0,3)]),(10,[(3,1,2),(3,0,3)]),(12,[(1,1,2),(0,4,0)]),(12,[(3,1,2),(3,4,0)]),(4,[(0,1,2)]),(4,[(1,0,1)]),(12,[(0,0,3),(3,4,1)]),(10,[(0,2,3),(3,4,1)]),(12,[(0,0,3),(1,4,2)]),(12,[(0,0,3),(3,4,2)]),(12,[(0,0,2),(3,4,1)]),(12,[(2,0,2),(1,4,1)]),(12,[(3,2,3),(1,4,1)]),(12,[(3,2,3),(3,4,0)]),(10,[(2,0,2),(0,1,2)]),(10,[(3,0,1)]),(10,[(0,1,2)]),(15,[(3,1,3)]),(15,[(0,1,3)]),(10,[(0,1,2),(3,4,3)]),(17,[(0,1,2)]),(18,[(0,0,2)]),(18,[(3,0,2)]),(18,[(3,0,3)]),(9,[(3,1,2)]),(18,[(1,0,3)]),(18,[(1,0,2)]),(18,[(2,2,3),(1,4,0)]),(17,[(0,0,2)]),(18,[(2,0,2)]),(18,[(2,0,3)]),(18,[(0,2,3)]),(18,[(1,2,3)]),(18,[(3,2,3)]),(18,[(2,2,3)]),(18,[(3,2,3),(3,4,0)]),(18,[(3,2,3),(1,4,0)]),(18,[(2,2,3),(3,4,0)]),(17,[(0,0,2),(1,4,1)]),(17,[(0,0,2),(3,4,1)]),(4,[(0,1,2),(3,3,0)]),(17,[(2,0,1)]),(17,[(0,0,1)]),(14,[(1,0,2)]),(18,[(2,0,3),(1,4,2)]),(18,[(2,0,3),(3,4,2)]),(18,[(2,0,2),(1,4,3)]),(10,[(1,0,1)]),(10,[(1,0,2)]),(12,[(3,1,3)]),(10,[(0,1,3)]),(10,[(0,2,3)]),(10,[(1,1,2)]),(10,[(0,0,2),(3,4,1)]),(10,[(0,0,1),(3,4,2)]),(10,[(0,0,3),(3,4,1)]),(10,[(0,0,1),(0,1,2)]),(10,[(3,1,2),(0,0,1)]),(10,[(0,0,1),(0,2,3)]),(10,[(3,2,3),(0,0,1)]),(10,[(1,0,1),(0,4,2)]),(10,[(1,0,1),(2,4,2)]),(10,[(2,0,1),(3,4,2)]),(10,[(2,0,1),(3,4,3)]),(10,[(2,0,1),(0,1,2)]),(10,[(2,0,1),(0,2,3)]),(10,[(3,2,3),(2,0,1)]),(10,[(3,0,1),(3,4,2)]),(10,[(3,0,1),(1,4,2)]),(10,[(3,0,1),(3,4,3)]),(18,[(0,0,3)]),(10,[(3,0,1),(3,0,2)]),(10,[(0,0,3),(3,4,2)]),(10,[(3,0,3),(3,4,2)]),(10,[(0,0,2),(0,1,2)]),(10,[(2,1,2),(0,0,2)]),(10,[(0,1,3),(0,0,2)]),(10,[(3,1,3),(0,0,2)]),(10,[(1,0,2),(0,4,1)]),(10,[(1,0,2),(2,4,1)]),(10,[(2,0,2),(3,4,1)]),(10,[(2,0,2),(3,4,3)]),(10,[(2,0,2),(0,1,3)]),(10,[(2,0,2),(3,1,3)]),(10,[(3,0,2),(1,4,1)]),(10,[(3,0,2),(3,0,3)]),(10,[(3,1,2),(3,0,2)]),(10,[(0,0,3),(0,1,2)]),(10,[(0,0,3),(1,1,2)]),(10,[(2,1,2),(0,0,3)]),(10,[(3,1,2),(0,0,3)]),(10,[(0,1,2),(3,4,0)]),(10,[(0,1,3),(3,4,2)]),(10,[(1,1,2),(2,4,0)]),(10,[(3,1,2),(1,4,0)]),(10,[(3,1,3),(1,4,0)]),(10,[(3,1,3),(3,4,2)]),(10,[(3,2,3),(1,4,0)]),(10,[(3,2,3),(3,4,1)]),(10,[(0,0,1)]),(10,[(2,0,1)]),(10,[(0,0,2)]),(10,[(2,0,2)]),(10,[(0,0,3)]),(10,[(2,1,2)]),(10,[(3,1,2)]),(10,[(3,1,3)]),(10,[(3,2,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,7,11,12,13,14,15,16,17,20,21,22,23,24,25,27,31],[0,1,2,3,4,5,8,9,10,18,19,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,2048,4096,8192,16384,32768,65536,131072,1048576,2097152,4194304,8388608,16777216,33554432,134217728,2147483648]
def s16_QM : List Nat := [1,2,4,8,16,32,256,512,1024,262144,524288,67108864,268435456,536870912,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 219 219 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[6,25,54,11,36,74,69,8,67,10,70,21,71,3,27,19],[59,58,1,22,37,12,128,66,132,56,4,55,153,73,134,129],[133,62,2,44,136,139,142,131,76,30,9,126,18,77,152,5],[28,127,16,140,145,144,137,46,81,29,20,23,89,13,83,94],[78,84,65,141,143,97,88,181,85,42,115,160,38,87,123,31],[90,43,51,354,118,223,353,80,105,120,877,219,221,322,106,220],[227,263,48,122,161,242,256,258,265,271,277,40,313,314,317,342],[344,355,63,114,130,32,228,231,237,238,241,248,249,254,255,257],[261,266,287,291,312,49,320,321,334,336,343,345,356,361,371,403],[426,449,79,162,222,224,226,229,232,236,239,34,240,243,259,260],[262,264,267,269,274,275,276,279,283,284,285,288,289,41,310,311],[316,318,319,328,329,333,338,339,340,341,347,352,357,358,360,364],[367,72,379,380,421,422,445,446,447,91,491,124,822,138,1027,1144],[1229,178,24,26,230,233,234,235,244,245,246,247,35,250,251,252],[253,272,273,280,281,282,286,39,290,292,293,295,296,297,304,315],[52,324,327,335,57,349,359,362,365,370,372,374,375,381,382,414],[416,423,425,428,431,434,438,442,443,450,451]]
def s16_d_3 : List (List Nat) := [[w5,w122,w212,w2],[w8,w1,w185,w65],[w33,w7,w8,w21],[w415,w1,w6,w53],[w69,w35,w18,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [128975071]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 5 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w19,w12,w21,w2,w3],[w12,w0,w115,w2,w3],[w25,w7,w12,w9,w3],[w12,w0,w251,w2,w3],[w12,w0,w40,w2,w11],[w12,w1,w0,w40,w252],[w142,w12,w1,w0,w40],[w12,w1,w0,w80,w3],[w12,w10,w0,w27,w3],[w54,w12,w10,w0,w3],[w12,w116,w1,w0,w3],[w12,w1,w0,w143,w3],[w28,w12,w0,w27,w3],[w213,w12,w1,w0,w3],[w71,w12,w1,w48,w3],[w12,w1,w0,w253,w3],[w12,w1,w0,w254,w3],[w25,w12,w1,w61,w3],[w49,w12,w1,w0,w11],[w25,w12,w35,w1,w3],[w12,w123,w1,w0,w3],[w144,w12,w1,w0,w3],[w49,w7,w12,w1,w0],[w7,w255,w1,w0,w2],[w7,w12,w1,w0,w62],[w12,w0,w27,w101,w3],[w49,w12,w0,w27,w3],[w12,w0,w132,w27,w3],[w256,w12,w0,w27,w3],[w55,w12,w0,w101,w3],[w55,w49,w12,w0,w3],[w54,w12,w0,w257,w3],[w54,w12,w214,w0,w3],[w57,w79,w1,w0,w3],[w57,w145,w1,w0,w3],[w58,w76,w1,w0,w2],[w5,w6,w115,w2,w3],[w5,w0,w115,w20,w2],[w7,w76,w9,w0,w2],[w33,w5,w16,w2,w11],[w145,w1,w0,w18,w3],[w416,w1,w0,w18,w3],[w5,w24,w40,w2,w3],[w215,w1,w0,w40,w2],[w5,w44,w0,w40,w2],[w5,w24,w40,w2],[w305,w5,w0,w40,w2],[w417,w1,w0,w40,w2],[w186,w1,w0,w124,w3],[w79,w1,w51,w0,w3],[w33,w17,w7,w5,w2],[w33,w183,w1,w2,w3],[w38,w186,w1,w0,w3],[w38,w76,w1,w2,w3],[w45,w76,w1,w0,w2],[w7,w5,w24,w13,w2],[w5,w24,w212,w2,w3],[w7,w5,w122,w24,w2],[w54,w5,w0,w2,w59],[w76,w1,w0,w2,w59],[w418,w1,w0,w2,w59],[w7,w5,w0,w143,w2],[w28,w7,w76,w0,w2],[w43,w1,w6,w61,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 5) (nx := s16_x_3) (decHints s16_P 19 [16694929013552675964,12695501447109807600,4228052919]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w79,w1,w0,w70,w3],[w187,w5,w0,w27,w2],[w146,w1,w0,w2,w11],[w419,w1,w0,w2,w3],[w43,w35,w1,w6,w3],[w79,w31,w1,w0,w3],[w7,w188,w1,w0,w2],[w7,w146,w1,w0,w2],[w5,w0,w53,w21,w2],[w41,w43,w0,w21,w3],[w43,w6,w24,w21,w3],[w34,w420,w6,w0,w2],[w34,w76,w0,w2,w3],[w41,w76,w1,w0,w2],[w79,w0,w27,w2,w3],[w55,w79,w0,w2,w3],[w49,w79,w1,w0,w3],[w79,w1,w0,w62,w3],[w76,w1,w0,w2,w110],[w22,w188,w1,w0,w3],[w258,w0,w27,w2,w3],[w55,w258,w0,w2,w3],[w33,w188,w1,w0,w3],[w188,w146,w1,w0,w3],[w421,w146,w1,w0,w3],[w15,w1,w6,w306,w3],[w307,w15,w1,w6,w3],[w7,w15,w0,w18,w3],[w15,w116,w0,w2,w3],[w15,w94,w0,w2,w3],[w15,w37,w1,w6,w3],[w14,w15,w0,w20,w11],[w259,w15,w0,w2,w3],[w111,w15,w0,w2,w3],[w15,w1,w6,w61,w3],[w15,w35,w1,w6,w3],[w15,w125,w0,w2,w3],[w33,w15,w1,w6,w3],[w15,w1,w6,w63,w3],[w15,w1,w50,w0,w65],[w422,w1,w6,w0,w3],[w15,w102,w6,w0,w3],[w15,w125,w6,w0,w3],[w216,w1,w6,w0,w3],[w15,w46,w6,w0,w3],[w22,w216,w1,w0,w3],[w22,w15,w46,w0,w3],[w423,w1,w0,w2,w3],[w15,w117,w0,w2,w3],[w165,w8,w6,w21,w3],[w189,w1,w0,w18,w3],[w8,w1,w61,w18,w3],[w82,w1,w0,w18,w3],[w8,w35,w1,w18,w3],[w424,w1,w0,w18,w3],[w166,w8,w1,w6,w3],[w8,w1,w112,w3,w65],[w84,w8,w1,w112,w3],[w8,w1,w6,w185,w3],[w19,w8,w1,w50,w65],[w308,w8,w1,w6,w3],[w19,w8,w102,w6,w3],[w19,w8,w125,w6,w3],[w133,w1,w0,w260,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 5) (nx := s16_x_3) (decHints s16_P 12 [13452832060737130107,17972787895]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w82,w1,w6,w73,w3],[w82,w1,w0,w217,w3],[w82,w35,w1,w6,w3],[w147,w35,w1,w6,w3],[w8,w1,w0,w64,w20],[w7,w8,w0,w21,w20],[w33,w7,w8,w1,w6],[w7,w8,w1,w6,w63],[w8,w1,w50,w0,w64],[w7,w8,w50,w0,w21],[w7,w218,w1,w6,w0],[w33,w8,w1,w21,w3],[w8,w1,w6,w53,w73],[w118,w8,w1,w6,w53],[w190,w8,w1,w50,w0],[w425,w102,w6,w0,w3],[w426,w1,w85,w0,w3],[w4,w1,w18,w148,w3],[w4,w1,w18,w427,w3],[w428,w1,w0,w18,w3],[w429,w1,w0,w18,w3],[w118,w4,w1,w18,w3],[w118,w4,w1,w18,w59],[w95,w1,w61,w18,w3],[w33,w4,w1,w18,w11],[w430,w1,w0,w18,w3],[w69,w35,w16,w2,w3],[w23,w35,w1,w18,w3],[w95,w35,w1,w18,w3],[w167,w35,w1,w18,w3],[w431,w1,w0,w18,w3],[w7,w69,w0,w18,w3],[w33,w7,w4,w1,w18],[w4,w1,w0,w191,w309],[w432,w1,w0,w18,w3],[w433,w1,w0,w18,w3],[w434,w1,w0,w18,w3],[w435,w1,w0,w18,w3],[w69,w0,w18,w21,w3],[w436,w1,w0,w18,w3],[w88,w69,w0,w18,w3],[w437,w1,w0,w18,w3],[w67,w186,w1,w0,w3],[w438,w1,w0,w18,w3],[w439,w1,w0,w18,w3],[w440,w1,w0,w18,w3],[w88,w186,w1,w0,w3],[w33,w310,w16,w2,w3],[w33,w441,w1,w16,w3],[w33,w81,w1,w16,w3],[w33,w69,w16,w2,w3],[w192,w81,w1,w0,w3],[w442,w1,w0,w2,w3],[w81,w1,w0,w149,w3],[w81,w1,w6,w112,w3],[w4,w1,w185,w2,w65],[w19,w261,w4,w1,w2],[w81,w1,w0,w168,w3],[w193,w81,w1,w0,w3],[w19,w81,w1,w119,w3],[w443,w1,w0,w126,w3],[w81,w1,w0,w126,w3],[w194,w81,w1,w0,w3],[w38,w311,w1,w6,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 5) (nx := s16_x_3) (decHints s16_P 22 [16074175207963488559,16870391389638065920,8623121888618134192,45363115]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w38,w219,w1,w0,w3],[w444,w1,w0,w2,w3],[w38,w262,w1,w2,w3],[w219,w1,w0,w3,w96],[w45,w219,w1,w0,w3],[w45,w262,w1,w0,w2],[w445,w10,w0,w2,w3],[w446,w10,w0,w2,w3],[w89,w4,w1,w447,w3],[w448,w89,w4,w1,w3],[w7,w4,w10,w24,w13],[w7,w4,w10,w122,w24],[w69,w0,w80,w2,w3],[w449,w0,w80,w2,w3],[w81,w10,w0,w27,w3],[w450,w10,w0,w2,w3],[w54,w312,w10,w0,w3],[w81,w1,w94,w0,w3],[w451,w1,w94,w0,w3],[w452,w31,w1,w0,w3],[w147,w31,w1,w24,w3],[w453,w31,w1,w0,w3],[w263,w31,w1,w24,w3],[w4,w1,w122,w212,w2],[w220,w81,w1,w0,w3],[w69,w0,w97,w2,w3],[w69,w0,w169,w2,w3],[w49,w127,w4,w1,w0],[w454,w31,w1,w0,w3],[w455,w31,w1,w0,w3],[w456,w31,w1,w0,w3],[w457,w31,w1,w0,w3],[w22,w458,w1,w0,w3],[w313,w1,w0,w64,w3],[w4,w1,w63,w64,w2],[w4,w1,w0,w64,w62],[w81,w1,w0,w64,w3],[w69,w0,w64,w2,w3],[w33,w7,w4,w21,w2],[w314,w7,w4,w0,w2],[w103,w313,w1,w0,w3],[w103,w81,w1,w0,w3],[w170,w4,w0,w2,w134],[w170,w4,w0,w53,w2],[w4,w102,w0,w53,w2],[w81,w1,w6,w0,w53],[w69,w6,w0,w53,w2],[w69,w0,w150,w2,w3],[w310,w117,w0,w2,w3],[w69,w117,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 5) (nx := s16_x_3) (decHints s16_P 9 [1364591859065878480,179765471]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := ((s16_d_4_0 ++ s16_d_4_1) ++ (s16_d_4_2 ++ s16_d_4_3))
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append s16_l_4_0 s16_l_4_1) (LevelN_append s16_l_4_2 s16_l_4_3))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 242 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w12,w1,w0,w21,w2,w3],[w12,w0,w21,w2,w3],[w12,w459,w1,w0,w2,w3],[w264,w12,w9,w1,w2,w3],[w19,w264,w12,w1,w2,w3],[w12,w1,w93,w0,w2,w3],[w12,w1,w0,w460,w2,w3],[w315,w12,w9,w1,w2,w3],[w12,w1,w0,w2,w74,w3],[w12,w461,w1,w0,w2,w3],[w265,w12,w1,w0,w2,w11],[w7,w265,w12,w1,w0,w2],[w12,w1,w44,w0,w2,w3],[w12,w44,w0,w2,w3],[w12,w1,w462,w0,w2,w3],[w316,w7,w12,w1,w0,w2],[w57,w12,w1,w0,w3],[w58,w12,w1,w0,w2,w3],[w7,w12,w9,w0,w2,w3],[w12,w9,w1,w6,w2,w3],[w25,w12,w9,w1,w2,w3],[w25,w12,w9,w1,w3],[w12,w0,w16,w2,w3,w11],[w39,w12,w0,w16,w2,w3],[w12,w1,w0,w18,w3],[w12,w1,w0,w120,w2,w3],[w12,w1,w0,w2,w151],[w12,w1,w0,w40,w2,w3],[w12,w1,w0,w40,w2],[w19,w12,w0,w2,w3,w11],[w19,w12,w1,w6,w2,w3],[w17,w463,w1,w0,w2,w3],[w17,w12,w1,w0,w124,w3],[w17,w12,w1,w51,w0,w3],[w12,w1,w51,w0,w3],[w128,w12,w1,w0,w2,w3],[w12,w1,w66,w0,w2,w3],[w17,w12,w30,w0,w2,w3],[w17,w7,w12,w0,w2,w3],[w38,w12,w1,w0,w2,w3],[w45,w12,w1,w0,w2,w3],[w12,w10,w1,w13,w0,w3],[w12,w10,w1,w0,w3,w60],[w26,w12,w10,w1,w0,w3],[w56,w12,w10,w1,w0,w3],[w28,w12,w1,w13,w0,w3],[w28,w12,w1,w0,w3,w60],[w26,w28,w12,w1,w0,w3],[w28,w56,w12,w1,w0,w3],[w71,w12,w1,w0,w2,w3],[w12,w30,w1,w0,w48,w3],[w25,w12,w30,w1,w0,w3],[w12,w1,w0,w48,w3,w11],[w25,w12,w1,w0,w3,w11],[w12,w1,w13,w0,w2,w11],[w12,w1,w61,w0,w2,w3],[w12,w1,w0,w20,w2,w11],[w12,w1,w0,w70,w3],[w12,w1,w135,w0,w2,w3],[w39,w12,w1,w0,w48,w3],[w39,w25,w12,w1,w0,w3],[w12,w35,w1,w0,w2,w3],[w7,w12,w1,w0,w98,w3],[w7,w12,w31,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 253 [12695858279745893149,15523924421102760408,12932983734163157183,8408977757239997626,12731688292684609287,1186653744245996016,9939575457818965873,3386762995869356209,15207302102223353812,17148883803116187829,4268069645480278367,1291876686499952563,66687798306728960,4469542113084377631,17523513850421354995,4752475879377002405,12370042031349347196,3879235368368066743,4134203264401764531,819381425579668349,11470885933797279023,840777907491847945,1005939520148580855,4494448159950085906,795982608380842992,6772130366753880891,3085170443]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w12,w31,w1,w0,w3],[w7,w12,w1,w0,w48,w3],[w25,w7,w12,w1,w0,w3],[w7,w12,w1,w13,w0,w2],[w26,w7,w12,w1,w0,w2],[w7,w12,w1,w0,w20,w2],[w32,w7,w12,w1,w0,w2],[w34,w12,w0,w2,w3],[w41,w12,w1,w0,w2,w3],[w12,w1,w0,w104,w2,w3],[w12,w1,w0,w27,w2,w3],[w12,w13,w0,w27,w2,w3],[w12,w0,w27,w2,w3],[w55,w12,w13,w0,w2,w3],[w55,w12,w0,w2,w3],[w12,w1,w13,w0,w101,w3],[w49,w12,w1,w13,w0,w3],[w49,w12,w1,w0,w3],[w12,w221,w0,w2,w3],[w54,w12,w1,w0,w2,w3],[w54,w12,w0,w2,w3],[w255,w1,w0,w2,w3],[w12,w1,w46,w0,w2,w3],[w12,w1,w0,w62,w3],[w12,w1,w90,w0,w2,w3],[w33,w12,w1,w0,w2,w3],[w12,w136,w0,w2,w3],[w12,w1,w63,w0,w2,w3],[w22,w57,w5,w1,w0,w3],[w67,w57,w5,w1,w0,w3],[w26,w58,w5,w1,w0,w2],[w32,w58,w5,w1,w0,w2],[w7,w5,w0,w115,w2,w3],[w5,w0,w115,w2,w3],[w7,w5,w9,w6,w2,w3],[w25,w7,w5,w9,w2,w3],[w7,w5,w9,w13,w0,w2],[w26,w7,w5,w9,w0,w2],[w7,w5,w9,w0,w20,w2],[w32,w7,w5,w9,w0,w2],[w5,w9,w0,w21,w2,w3],[w5,w9,w6,w21,w2,w3],[w79,w9,w1,w0,w2,w3],[w5,w9,w86,w0,w2,w3],[w5,w9,w0,w27,w2,w3],[w76,w9,w1,w0,w2,w3],[w5,w9,w46,w0,w2,w3],[w5,w1,w0,w2,w148,w3],[w215,w9,w1,w0,w2,w3],[w317,w5,w1,w0,w2,w3],[w105,w5,w9,w0,w2,w3],[w5,w9,w1,w121,w2,w3],[w5,w171,w1,w0,w2,w3],[w5,w9,w44,w0,w2,w3],[w145,w9,w1,w0,w2,w3],[w5,w266,w1,w0,w2,w3],[w5,w9,w1,w119,w2,w3],[w5,w0,w16,w2,w172],[w28,w5,w0,w18,w3],[w28,w5,w0,w120,w2,w3],[w5,w0,w16,w20,w2,w11],[w5,w0,w251,w2,w3],[w67,w5,w1,w0,w18,w3],[w464,w1,w0,w18,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 212 [17722565065677683515,85537551589245039,1202479959611798513,17344121614509345552,13735937013511372626,18361369168829727410,11464741536386862852,12948218269851387133,1382621852416028675,4247649889132048561,1270858177481847779,3634382910049160049,3593999440592681651,76561352406026999,21810446112654383,1366777045378718511,5550646061963735164,17460191938206545019,51139432854408516,1057073908775189769,14049448797343822919,8623042463375159296,3708634524778998699]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w5,w0,w18,w21,w3],[w88,w5,w1,w0,w18,w3],[w33,w5,w1,w16,w2,w3],[w192,w5,w1,w0,w2,w3],[w145,w1,w0,w16,w2,w3],[w5,w1,w0,w149,w2,w3],[w5,w0,w40,w2,w36,w3],[w5,w0,w40,w2,w11],[w5,w1,w0,w40,w2,w106],[w32,w5,w1,w0,w40,w2],[w5,w0,w40,w2,w36],[w5,w1,w0,w40,w2,w252],[w142,w5,w1,w0,w40,w2],[w19,w5,w24,w2,w3],[w19,w5,w6,w2,w3,w11],[w19,w5,w0,w20,w2,w11],[w5,w1,w6,w112,w2,w3],[w19,w5,w6,w21,w2,w3],[w19,w5,w21,w2,w3],[w5,w1,w0,w2,w168,w3],[w19,w5,w0,w2,w74,w3],[w5,w1,w0,w318,w2,w3],[w19,w215,w1,w0,w2,w3],[w19,w5,w1,w121,w2,w3],[w166,w5,w1,w0,w2,w3],[w19,w5,w44,w0,w2,w3],[w193,w5,w1,w0,w2,w3],[w19,w145,w1,w0,w2,w3],[w19,w5,w99,w0,w2,w3],[w19,w5,w1,w119,w2,w3],[w183,w1,w0,w2,w124,w3],[w183,w1,w51,w0,w2,w3],[w17,w186,w1,w0,w2,w3],[w22,w5,w1,w51,w0,w3],[w17,w7,w5,w13,w0,w2],[w17,w7,w5,w0,w20,w2],[w17,w79,w1,w0,w2,w3],[w5,w1,w0,w2,w126,w3],[w33,w17,w5,w1,w2,w3],[w194,w5,w1,w0,w2,w3],[w17,w145,w1,w0,w2,w3],[w38,w465,w1,w0,w2,w3],[w38,w5,w1,w2,w3,w60],[w26,w38,w5,w1,w2,w3],[w5,w195,w1,w0,w2,w3],[w26,w45,w5,w1,w0,w2],[w79,w10,w1,w0,w3],[w5,w1,w0,w80,w2,w3],[w5,w10,w0,w27,w2,w3],[w173,w5,w1,w0,w2,w3],[w54,w5,w10,w0,w2,w3],[w76,w10,w1,w0,w2,w3],[w5,w116,w1,w0,w2,w3],[w5,w1,w94,w0,w2,w3],[w5,w30,w24,w0,w2,w3],[w5,w30,w24,w2,w3],[w7,w5,w24,w0,w2,w3],[w7,w5,w24,w2,w3],[w7,w5,w13,w0,w2,w36],[w5,w24,w0,w21,w2,w3],[w5,w1,w24,w13,w2,w3],[w56,w5,w1,w24,w2,w3],[w5,w24,w21,w2,w3],[w5,w1,w122,w24,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 231 [10030764621942966135,4254554714725907503,11668845387641582475,8074378881216791216,1004830907423348464,8074373656040304752,59378919551333999,16070584018140072543,6120646655113540064,5727306874276525679,10677607260668164019,12990555072570358651,1445751073475859123,8002381880868410576,8033079264469035783,12720121384181817207,8061476252845732020,63881328058415800,12912014415346988719,4257361233104466611,8858979535183101745,13382368962848092475,5567710930921584569,2182679553310650383,683873621580961753,5239851953428085103,12990989675079007741,46839]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w196,w5,w1,w24,w2,w3],[w197,w5,w1,w0,w2,w3],[w5,w1,w222,w0,w2,w3],[w7,w5,w152,w0,w2,w3],[w118,w5,w1,w0,w2,w3],[w5,w1,w0,w2,w59,w60],[w26,w5,w1,w0,w2,w59],[w5,w1,w0,w2,w59,w267],[w118,w5,w1,w0,w2,w59],[w7,w174,w5,w0,w2,w3],[w28,w7,w5,w6,w0,w3],[w28,w7,w5,w13,w0,w2],[w26,w28,w7,w5,w0,w2],[w5,w1,w6,w223,w0,w3],[w28,w5,w6,w0,w21,w3],[w28,w5,w0,w21,w3],[w5,w1,w0,w143,w2,w3],[w28,w5,w0,w27,w2,w3],[w5,w1,w0,w2,w319,w3],[w28,w54,w5,w0,w2,w3],[w28,w5,w1,w0,w129,w3],[w213,w5,w1,w0,w2,w3],[w28,w76,w1,w0,w2,w3],[w28,w5,w46,w0,w2,w3],[w220,w5,w1,w0,w2,w3],[w28,w5,w1,w85,w0,w3],[w268,w1,w0,w87,w2,w3],[w268,w37,w1,w0,w2,w3],[w5,w224,w1,w0,w2,w3],[w5,w1,w0,w97,w2,w3],[w111,w5,w1,w0,w2,w3],[w71,w5,w1,w2,w48,w3],[w22,w71,w5,w1,w2,w3],[w5,w175,w1,w0,w2,w3],[w198,w30,w1,w0,w2,w3],[w79,w30,w1,w0,w2,w3],[w5,w1,w50,w0,w2,w11],[w127,w5,w1,w0,w2,w3],[w5,w1,w6,w61,w2,w3],[w198,w1,w0,w2,w3,w11],[w5,w1,w0,w2,w225,w11],[w5,w1,w0,w2,w253,w3],[w79,w1,w0,w2,w3,w11],[w5,w1,w0,w2,w110,w11],[w5,w1,w0,w2,w269,w3],[w22,w5,w1,w0,w70,w3],[w5,w1,w0,w104,w2,w11],[w5,w1,w0,w254,w2,w3],[w25,w5,w1,w61,w2,w3],[w5,w13,w0,w27,w2,w11],[w55,w5,w13,w0,w2,w11],[w49,w5,w1,w0,w2,w11],[w187,w5,w1,w13,w0,w2],[w5,w61,w0,w27,w2,w3],[w33,w5,w1,w0,w2,w11],[w320,w5,w1,w0,w20,w2],[w321,w5,w1,w0,w2,w3],[w199,w5,w1,w0,w2,w3],[w5,w1,w0,w91,w48,w3],[w5,w1,w176,w0,w2,w3],[w5,w1,w0,w2,w270,w3],[w39,w198,w1,w0,w2,w3],[w226,w5,w1,w0,w2,w3],[w39,w79,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 129 [1230029288884077691,3386813701245829179,1192030110754064127,10696303890241624495,17490185744349952891,1160872260417008010,13967333955842551571,12902832289667473183,3107407535837720642,13519572103118647552,4263514490058879667,3163212073853087531,8063399077476034288,1421364776101147327,1080105087227]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w271,w5,w1,w0,w2,w3],[w5,w35,w1,w6,w2,w3],[w25,w5,w35,w1,w2,w3],[w137,w5,w1,w0,w2,w3],[w22,w5,w31,w1,w0,w3],[w5,w1,w0,w64,w2,w3],[w5,w123,w1,w0,w2,w3],[w7,w198,w1,w0,w2,w3],[w103,w5,w1,w0,w2,w3],[w7,w79,w1,w0,w2,w3],[w144,w5,w1,w0,w2,w3],[w49,w7,w5,w1,w0,w2],[w7,w76,w1,w0,w2],[w7,w5,w1,w0,w62,w2],[w33,w7,w5,w1,w0,w2],[w7,w5,w1,w63,w0,w2],[w34,w5,w0,w21,w2,w3],[w41,w5,w0,w21,w2,w3],[w5,w6,w24,w21,w2,w3],[w466,w0,w21,w2,w3],[w5,w13,w0,w21,w2,w3],[w5,w1,w6,w0,w2,w134],[w5,w1,w6,w0,w53,w2],[w34,w5,w6,w0,w2,w134],[w34,w5,w6,w0,w53,w2],[w34,w5,w0,w2,w3,w65],[w34,w41,w5,w0,w2,w3],[w34,w5,w13,w0,w2,w3],[w26,w34,w5,w0,w2,w3],[w5,w0,w200,w2,w3],[w26,w41,w5,w1,w0,w2],[w5,w6,w0,w27,w2,w3],[w55,w5,w6,w0,w2,w3],[w76,w1,w6,w0,w2,w3],[w79,w1,w13,w0,w2,w3],[w26,w79,w1,w0,w2,w3],[w26,w5,w1,w0,w2,w110],[w22,w5,w0,w27,w2,w3],[w22,w55,w5,w0,w2,w3],[w22,w49,w5,w1,w0,w3],[w22,w76,w1,w0,w2,w3],[w22,w5,w1,w0,w62,w3],[w55,w5,w0,w27,w2,w3],[w5,w0,w27,w2,w101,w3],[w49,w5,w0,w27,w2,w3],[w5,w0,w132,w27,w2,w3],[w256,w5,w0,w27,w2,w3],[w55,w5,w0,w2,w101,w3],[w55,w49,w5,w0,w2,w3],[w258,w1,w13,w0,w2,w3],[w54,w5,w0,w2,w257,w3],[w54,w5,w214,w0,w2,w3],[w467,w76,w1,w0,w2,w3],[w188,w1,w0,w2,w3],[w76,w1,w0,w2,w468,w3],[w255,w76,w1,w0,w2,w3],[w5,w0,w150,w2,w3],[w5,w1,w201,w0,w2,w3],[w146,w1,w0,w20,w2,w3],[w33,w146,w1,w0,w2,w3],[w146,w1,w0,w2,w3],[w5,w227,w1,w0,w2,w3],[w5,w121,w0,w228,w2,w3],[w5,w0,w228,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 203 [9168144659774486351,1418935105610252336,17311557069165234961,11741305470679376371,10551831610523227215,5734278699237768623,8933732840424061112,16210624201612637323,13365411594775526153,10441516912169842615,13775235219750652912,13805638490641090497,17346214157169573648,13987600659443069469,17853035815815160287,8511717662667088413,2440737838268030449,2440806798537206588,10935513535559297535,17388182588361846571,2247035814280163869,14116259735465602835,2197694917159360511,3593656391461772916,3683371800457426097,11520160065532196599,124157]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w322,w5,w121,w0,w2,w3],[w5,w202,w1,w0,w2,w3],[w5,w202,w44,w0,w2,w3],[w323,w5,w44,w0,w2,w3],[w5,w229,w1,w0,w2,w3],[w203,w1,w0,w324,w2,w3],[w15,w1,w0,w469,w2,w3],[w15,w470,w1,w0,w2,w3],[w15,w471,w1,w0,w2,w3],[w15,w325,w1,w6,w0,w3],[w15,w1,w6,w0,w3,w272],[w15,w1,w13,w0,w2,w272],[w15,w1,w306,w0,w2,w3],[w307,w15,w1,w0,w2,w3],[w15,w203,w1,w6,w0,w3],[w15,w203,w1,w13,w0,w2],[w26,w15,w203,w1,w0,w2],[w14,w15,w0,w16,w2,w3],[w7,w15,w0,w16,w2,w3],[w15,w1,w0,w18,w2,w3],[w15,w1,w0,w18,w3],[w15,w1,w0,w120,w2,w3],[w47,w15,w1,w0,w2,w3],[w15,w1,w51,w0,w2,w3],[w128,w15,w1,w0,w2,w3],[w15,w1,w66,w0,w2,w3],[w17,w14,w15,w0,w2,w3],[w17,w15,w0,w2,w3,w11],[w17,w15,w1,w6,w0,w3],[w22,w17,w15,w1,w0,w3],[w15,w10,w6,w0,w3],[w15,w10,w13,w0,w2,w3],[w15,w10,w0,w2,w3,w60],[w26,w15,w10,w0,w2,w3],[w56,w15,w10,w0,w2,w3],[w15,w37,w1,w0,w2,w3],[w113,w15,w1,w0,w2,w3],[w15,w1,w72,w0,w2,w3],[w14,w15,w0,w2,w3,w11],[w14,w7,w15,w0,w2,w3],[w14,w15,w1,w6,w0,w3],[w14,w15,w1,w0,w20,w3],[w14,w15,w0,w87,w2,w3],[w14,w15,w37,w0,w2,w3],[w14,w15,w0,w2,w3,w130],[w14,w15,w72,w0,w2,w3],[w14,w15,w13,w0,w2,w3],[w14,w15,w0,w2,w3,w60],[w26,w14,w15,w0,w2,w3],[w56,w14,w15,w0,w2,w3],[w15,w1,w6,w0,w3,w11],[w22,w15,w1,w0,w3,w11],[w15,w1,w13,w0,w2,w11],[w15,w1,w61,w0,w2,w3],[w15,w1,w0,w20,w2,w11],[w15,w1,w0,w70,w2,w3],[w7,w472,w1,w0,w2,w3],[w15,w35,w1,w0,w2,w3],[w15,w31,w1,w0,w2,w3],[w7,w15,w1,w6,w0,w3],[w22,w7,w15,w1,w0,w3],[w7,w15,w1,w13,w0,w2],[w26,w7,w15,w1,w0,w2],[w7,w15,w1,w0,w20,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 151 [17992728836296601876,17333383285735375645,17293913957208904477,9210439550080846592,12932987341134017715,3710820369867193018,14354077504586349779,16839490600161042231,17314071961404120689,16074472639471595668,13245287869086482208,17294024540999912304,9184176251205586723,8012817961464564597,5414444539135894768,3119701484958871569,17849594026674581547,414326896640070157,1]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w32,w7,w15,w1,w0,w2],[w15,w1,w0,w21,w2,w3],[w15,w1,w50,w0,w2,w3],[w41,w15,w1,w0,w2,w3],[w15,w1,w6,w0,w20,w3],[w32,w15,w1,w6,w0,w3],[w15,w1,w6,w0,w473,w3],[w15,w1,w6,w0,w21,w3],[w47,w15,w1,w6,w0,w3],[w15,w1,w50,w6,w0,w3],[w15,w1,w6,w0,w3,w65],[w84,w15,w1,w6,w0,w3],[w41,w15,w1,w6,w0,w3],[w15,w1,w6,w13,w0,w3],[w26,w15,w1,w6,w0,w3],[w22,w15,w1,w13,w0,w3],[w26,w22,w15,w1,w0,w3],[w15,w1,w93,w0,w2,w3],[w15,w1,w0,w104,w2,w3],[w15,w1,w0,w474,w2,w3],[w15,w1,w0,w27,w2,w3],[w49,w15,w1,w0,w2,w3],[w15,w475,w1,w0,w2,w3],[w54,w15,w1,w0,w2,w3],[w15,w1,w0,w129,w2,w3],[w15,w1,w0,w129,w3],[w15,w216,w1,w0,w2,w3],[w216,w1,w0,w2,w3],[w15,w1,w46,w0,w2,w3],[w15,w46,w0,w2,w3],[w15,w1,w0,w62,w2,w3],[w15,w476,w1,w0,w2,w3],[w15,w1,w90,w0,w2,w3],[w15,w90,w0,w2,w3],[w15,w1,w85,w0,w2,w3],[w15,w1,w85,w0,w3],[w15,w1,w0,w2,w74,w3],[w33,w15,w1,w0,w2,w3],[w15,w1,w44,w0,w2,w3],[w15,w1,w63,w0,w2,w3],[w58,w8,w1,w6,w0,w3],[w22,w58,w8,w1,w0,w3],[w32,w58,w8,w1,w0,w2],[w8,w9,w1,w6,w20,w3],[w32,w8,w9,w1,w6,w3],[w8,w9,w6,w21,w3],[w8,w9,w1,w6,w3,w65],[w41,w8,w9,w1,w6,w3],[w8,w171,w1,w0,w2,w3],[w211,w1,w0,w2,w3,w11],[w7,w211,w1,w0,w2,w3],[w8,w37,w1,w16,w2,w3],[w189,w1,w0,w16,w2,w3],[w8,w1,w61,w16,w2,w3],[w8,w1,w0,w18,w3,w11],[w8,w1,w0,w120,w2,w11],[w82,w1,w0,w16,w2,w3],[w8,w35,w1,w16,w2,w3],[w7,w8,w1,w0,w18,w3],[w8,w1,w0,w18,w21,w3],[w8,w1,w0,w18,w3,w230],[w88,w8,w1,w0,w18,w3],[w33,w8,w1,w16,w2,w3],[w8,w44,w0,w16,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 162 [540197968548640764,11203917089147204275,18218075872301904654,2157838998755572499,4746729100473768756,17849946322226771893,8970100906603289479,13313172048813830367,17278200038382702819,3963471934003083120,8606567034172683067,2157404670018156339,14191734659383767220,16108004740548833931,12914547782583893057,15346502264103335865,17993341621593155571,18324922085153938315,1521639699721959223,7797424233463]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w8,w1,w0,w326,w2,w3],[w8,w1,w0,w100,w3,w327],[w328,w8,w1,w0,w100,w3],[w32,w8,w1,w0,w40,w2],[w142,w8,w1,w0,w40,w2],[w19,w8,w1,w6,w20,w3],[w32,w19,w8,w1,w6,w3],[w8,w1,w6,w112,w3],[w19,w8,w1,w50,w6,w3],[w19,w8,w1,w6,w3,w65],[w84,w19,w8,w1,w6,w3],[w19,w41,w8,w1,w6,w3],[w166,w8,w1,w0,w2,w3],[w19,w8,w44,w0,w2,w3],[w133,w1,w0,w2,w3,w153],[w133,w1,w66,w0,w2,w3],[w133,w1,w0,w2,w3,w11],[w7,w133,w1,w0,w2,w3],[w133,w1,w6,w0,w3],[w17,w8,w1,w0,w260,w3],[w8,w1,w66,w0,w2,w11],[w8,w1,w66,w6,w0,w3],[w22,w8,w1,w66,w0,w3],[w17,w189,w1,w0,w2,w3],[w17,w82,w1,w0,w2,w3],[w329,w8,w1,w0,w2,w3],[w38,w8,w1,w6,w3],[w38,w8,w1,w2,w3,w60],[w45,w8,w1,w6,w0,w3],[w26,w45,w8,w1,w0,w2],[w8,w1,w0,w80,w2,w3],[w8,w10,w0,w27,w2,w3],[w173,w8,w1,w0,w2,w3],[w54,w8,w10,w0,w2,w3],[w8,w116,w1,w0,w2,w3],[w8,w1,w94,w0,w2,w3],[w8,w37,w1,w6,w3],[w8,w37,w1,w0,w20,w3],[w8,w1,w72,w0,w2,w11],[w8,w1,w72,w6,w0,w3],[w14,w8,w1,w0,w20,w11],[w14,w7,w8,w1,w0,w20],[w41,w14,w8,w1,w0,w3],[w8,w1,w0,w97,w2,w3],[w14,w8,w0,w27,w2,w3],[w8,w1,w330,w0,w2,w3],[w14,w54,w8,w0,w2,w3],[w259,w8,w1,w0,w2,w3],[w111,w8,w1,w0,w2,w3],[w33,w14,w8,w1,w0,w3],[w22,w71,w8,w1,w3],[w8,w1,w0,w169,w2,w3],[w8,w30,w0,w21,w2,w3],[w8,w1,w6,w0,w169,w3],[w8,w30,w6,w0,w21,w3],[w189,w1,w6,w0,w3],[w8,w1,w50,w0,w2,w11],[w127,w8,w1,w0,w2,w3],[w8,w1,w6,w0,w20,w11],[w8,w1,w50,w6,w0,w11],[w127,w8,w1,w6,w0,w3],[w8,w1,w6,w13,w0,w11],[w8,w1,w6,w61,w3],[w22,w8,w1,w13,w0,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 162 [12334857673428694706,15563454269884169131,13785311736150359679,2859891144558722874,1007040852492007408,11184893853897077587,10024503596644900339,6591987697405635499,12951280363678436187,17382550624425064393,17842042548650594119,12844003416445432595,3004600252396843289,10040760302270782258,18125735035948182427,12915533041730903838,13168870255222045113,17540530105198799641,601680789061546]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w8,w1,w0,w104,w2,w11],[w49,w8,w1,w0,w2,w11],[w187,w8,w1,w13,w0,w2],[w8,w1,w273,w0,w3],[w199,w8,w1,w0,w3],[w8,w1,w176,w0,w2,w3],[w8,w1,w6,w176,w0,w3],[w8,w1,w176,w0,w3],[w226,w8,w1,w0,w3],[w82,w1,w0,w73,w2,w3],[w82,w35,w1,w0,w2,w3],[w82,w31,w1,w0,w2,w3],[w7,w82,w1,w6,w0,w3],[w22,w7,w82,w1,w0,w3],[w26,w7,w82,w1,w0,w2],[w32,w7,w82,w1,w0,w2],[w82,w1,w6,w0,w3],[w7,w8,w1,w6,w73,w3],[w7,w8,w1,w0,w217,w3],[w7,w8,w35,w1,w6,w3],[w8,w35,w1,w6,w3],[w8,w1,w0,w64,w2,w3],[w7,w8,w0,w21,w2,w3],[w7,w8,w1,w6,w0,w20],[w32,w7,w8,w1,w6,w0],[w8,w1,w6,w0,w64,w3],[w331,w8,w1,w6,w0,w3],[w7,w8,w6,w0,w21,w3],[w34,w7,w8,w6,w0,w3],[w7,w8,w1,w50,w6,w0],[w84,w7,w8,w1,w6,w0],[w7,w8,w1,w6,w13,w0],[w26,w7,w8,w1,w6,w0],[w22,w7,w8,w1,w13,w0],[w26,w22,w7,w8,w1,w0],[w49,w7,w8,w1,w0,w2],[w7,w274,w8,w1,w0,w2],[w7,w218,w1,w0,w2],[w7,w8,w1,w0,w62,w2],[w33,w7,w8,w1,w0,w2],[w7,w275,w8,w1,w0,w2],[w7,w8,w1,w63,w0,w2],[w332,w1,w0,w21,w2,w3],[w8,w1,w0,w21,w20,w3],[w8,w1,w6,w0,w2,w134],[w8,w1,w6,w0,w53,w2],[w8,w1,w0,w200,w2,w3],[w8,w1,w125,w0,w2,w3],[w8,w1,w6,w0,w74,w3],[w33,w8,w1,w6,w3],[w8,w1,w44,w6,w0,w3],[w8,w1,w6,w63,w3],[w276,w8,w1,w6,w0,w3],[w332,w1,w6,w0,w21,w3],[w8,w1,w50,w0,w21,w3],[w41,w8,w1,w0,w21,w3],[w8,w1,w6,w24,w21,w3],[w8,w1,w6,w0,w333,w3],[w8,w1,w6,w0,w134],[w8,w1,w6,w0,w53,w3],[w8,w1,w6,w0,w53],[w8,w1,w277,w6,w0,w3],[w41,w47,w8,w1,w0,w3],[w8,w1,w6,w0,w200,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 247 [1043581169741117367,1079472528728723083,8868004910084090763,18125734694709521454,14203775704096271355,3142152767144718491,12915251566713239539,12968108228083169721,4490616233087278584,10025632242103983003,16071360799408325515,17994167160264404817,10055256159012201315,1582522118920651103,3571134737401576223,1007734151969824563,17370660907362238403,12821819466118651672,2346219342237759519,9176994048243339919,12370133877253149623,10355173170705304475,11184561631700367538,14391456820936799115,12830534935876108790,8893636372114405305,10059647365171695279,13168780058224473035,10031423776785613031,13190830533126093691,13310867478890396671,56]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w8,w1,w50,w0,w65],[w190,w8,w1,w6,w0,w3],[w8,w1,w102,w6,w0,w3],[w8,w102,w6,w0,w3],[w8,w231,w6,w0,w3],[w8,w1,w125,w6,w0,w3],[w8,w1,w6,w0,w27,w3],[w218,w1,w6,w0,w3],[w8,w1,w46,w6,w0,w3],[w22,w8,w1,w0,w27,w3],[w22,w8,w1,w46,w0,w3],[w8,w1,w0,w334,w2,w3],[w335,w1,w13,w0,w2,w3],[w335,w1,w0,w27,w2,w3],[w8,w1,w13,w0,w232,w3],[w54,w477,w1,w0,w2,w3],[w478,w1,w46,w0,w2,w3],[w479,w1,w90,w0,w2,w3],[w8,w1,w0,w150,w2,w3],[w8,w1,w85,w0,w150,w3],[w336,w8,w1,w85,w0,w3],[w8,w1,w117,w0,w2,w3],[w480,w1,w44,w0,w2,w3],[w8,w1,w0,w278,w2,w3],[w17,w4,w1,w2,w148,w3],[w4,w279,w1,w0,w141,w3],[w58,w4,w1,w24,w2,w3],[w58,w4,w1,w0,w20,w141],[w57,w4,w1,w0,w20,w154],[w57,w58,w4,w1,w0,w20],[w57,w4,w1,w0,w20,w11],[w7,w57,w4,w1,w0,w20],[w41,w57,w4,w1,w0,w3],[w57,w4,w1,w0,w110,w3],[w67,w57,w29,w1,w0,w3],[w4,w1,w337,w2,w3,w154],[w58,w4,w0,w21,w2,w3],[w481,w4,w1,w0,w2,w3],[w482,w83,w4,w1,w2,w3],[w83,w4,w1,w2,w483,w3],[w484,w83,w4,w1,w2,w3],[w83,w4,w485,w1,w2,w3],[w486,w83,w4,w1,w2,w3],[w83,w4,w487,w1,w2,w3],[w83,w4,w1,w20,w2,w3],[w67,w83,w4,w1,w2,w3],[w4,w9,w1,w18,w20,w3],[w67,w4,w9,w1,w18,w3],[w4,w9,w1,w191,w18,w3],[w88,w4,w9,w1,w18,w3],[w4,w1,w16,w2,w148,w3],[w4,w9,w1,w149,w2,w3],[w7,w4,w0,w280,w2,w3],[w4,w1,w0,w488,w2,w3],[w14,w4,w0,w115,w2,w3],[w233,w4,w1,w6,w2,w3],[w233,w4,w1,w0,w20,w2],[w4,w9,w1,w6,w70,w3],[w4,w1,w6,w115,w2,w3],[w4,w1,w0,w115,w20,w2],[w4,w9,w31,w1,w6,w3],[w234,w9,w0,w21,w2,w3],[w165,w4,w0,w21,w2,w3],[w165,w4,w1,w6,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 153 [6875945466617864951,2736133834088179890,8325840663857032183,16768378656156359871,16697298714887943872,430572413252057264,4158990193085891467,4085779818476702619,11184623203707991999,3725523357322131839,3977341731823893388,2159241877705679327,2498155544820005812,411428596494663688,4231048901306892511,554053320494792127,13421768091502858051,439]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w165,w4,w1,w2,w3],[w234,w9,w6,w21,w2,w3],[w165,w4,w6,w21,w2,w3],[w4,w9,w6,w18,w21,w3],[w4,w171,w1,w6,w2,w3],[w338,w9,w86,w0,w2,w3],[w25,w4,w171,w1,w2,w3],[w235,w9,w0,w27,w2,w3],[w339,w4,w0,w27,w2,w3],[w281,w9,w46,w0,w2,w3],[w29,w1,w0,w2,w148,w3],[w29,w9,w0,w2,w74,w3],[w489,w4,w1,w0,w2,w3],[w105,w282,w9,w0,w2,w3],[w29,w266,w1,w0,w2,w3],[w45,w4,w1,w0,w18,w3],[w174,w4,w0,w16,w2,w3],[w4,w10,w61,w16,w2,w3],[w4,w10,w0,w27,w2,w3],[w4,w1,w24,w18,w3],[w95,w1,w0,w18,w36,w3],[w167,w1,w0,w18,w36,w3],[w7,w4,w0,w283,w2,w3],[w4,w1,w0,w18,w172],[w118,w4,w1,w16,w2,w3],[w4,w1,w0,w18,w59,w3],[w118,w4,w1,w16,w2,w59],[w4,w1,w0,w18,w59],[w28,w7,w4,w0,w18,w3],[w23,w37,w1,w16,w2,w3],[w165,w4,w37,w1,w2,w3],[w4,w37,w1,w18,w3],[w4,w1,w61,w18,w2,w3],[w4,w1,w61,w18,w3],[w340,w4,w1,w0,w2,w3],[w4,w1,w0,w18,w20,w11],[w95,w1,w0,w18,w3,w11],[w4,w1,w0,w191,w18,w11],[w340,w4,w1,w0,w18,w3],[w33,w4,w1,w16,w2,w11],[w199,w4,w1,w16,w2,w3],[w4,w1,w0,w18,w490,w3],[w23,w35,w1,w16,w2,w3],[w339,w4,w35,w1,w2,w3],[w4,w35,w1,w18,w2,w3],[w4,w35,w1,w18,w3],[w7,w23,w1,w0,w18,w3],[w7,w4,w1,w0,w18,w20],[w4,w1,w0,w18,w309,w3],[w7,w95,w1,w0,w18,w3],[w7,w167,w1,w0,w18,w3],[w7,w4,w1,w0,w191,w18],[w33,w7,w4,w1,w16,w2],[w192,w7,w4,w1,w0,w2],[w88,w95,w1,w0,w2,w3],[w95,w1,w0,w18,w3,w106],[w67,w95,w1,w0,w18,w3],[w23,w1,w0,w18,w21,w3],[w88,w23,w1,w0,w18,w3],[w33,w4,w1,w18,w3],[w4,w44,w0,w18,w3],[w4,w136,w0,w18,w3],[w67,w29,w1,w0,w18,w3],[w67,w167,w1,w0,w18,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 170 [14131723559332969284,12343632998468123419,5269886805757675459,2374962696232526303,512831916172884371,17359038391354072566,2159070419563019040,5721391512475891991,5433201518902025213,4521609572904412731,8878279521795224415,933777703213447163,9736203841947106895,2157452072636768102,13299036479774485415,12956636164671089918,10370566314114801466,16138400719614998776,16086496898845634689,8897831672823624321,8378797088715535047,16117054985054155847,1088373519745]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w95,w1,w0,w18,w21,w3],[w95,w1,w0,w18,w3,w230],[w88,w95,w1,w0,w18,w3],[w167,w1,w0,w18,w21,w3],[w4,w102,w0,w18,w3],[w88,w491,w1,w0,w18,w3],[w88,w492,w1,w0,w18,w3],[w88,w29,w1,w0,w18,w3],[w88,w167,w1,w0,w18,w3],[w33,w341,w1,w16,w2,w3],[w33,w236,w1,w16,w2,w3],[w33,w4,w1,w185,w2,w3],[w33,w29,w1,w16,w2,w3],[w33,w23,w1,w16,w2,w3],[w192,w29,w1,w0,w2,w3],[w29,w1,w0,w149,w2,w3],[w493,w1,w0,w149,w2,w3],[w494,w1,w0,w149,w2,w3],[w4,w1,w24,w2,w151],[w4,w1,w24,w40,w2,w3],[w14,w4,w0,w40,w2,w11],[w142,w4,w1,w0,w2,w11],[w4,w1,w0,w40,w70,w2],[w105,w4,w1,w0,w40,w2],[w4,w1,w44,w0,w40,w2],[w4,w1,w24,w40,w2],[w305,w4,w1,w0,w40,w2],[w4,w1,w0,w40,w495,w2],[w83,w4,w1,w2,w124,w3],[w83,w4,w1,w51,w2,w3],[w17,w4,w1,w2,w168,w3],[w19,w194,w4,w1,w2,w3],[w19,w7,w4,w24,w2,w3],[w19,w4,w1,w6,w70,w3],[w19,w4,w31,w1,w6,w3],[w7,w4,w1,w0,w2,w168],[w166,w7,w4,w1,w0,w2],[w29,w1,w6,w112,w2,w3],[w496,w1,w6,w112,w2,w3],[w497,w1,w6,w112,w2,w3],[w4,w1,w112,w2,w3,w65],[w84,w4,w1,w112,w2,w3],[w4,w1,w6,w185,w2,w3],[w19,w4,w1,w50,w2,w65],[w308,w4,w1,w6,w2,w3],[w19,w4,w102,w6,w2,w3],[w84,w19,w41,w4,w1,w2],[w19,w4,w125,w6,w2,w3],[w166,w4,w1,w6,w2,w3],[w19,w4,w44,w6,w2,w3],[w29,w1,w0,w2,w168,w3],[w19,w284,w44,w0,w2,w3],[w193,w4,w1,w0,w498,w2],[w193,w29,w1,w0,w2,w3],[w19,w29,w99,w0,w2,w3],[w19,w285,w99,w0,w2,w3],[w19,w499,w99,w0,w2,w3],[w19,w29,w1,w119,w2,w3],[w237,w1,w51,w0,w3],[w237,w1,w0,w2,w3,w153],[w237,w1,w66,w0,w2,w3],[w109,w1,w0,w2,w126,w3],[w4,w1,w500,w0,w3],[w501,w4,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 127 [11238583465160679671,5148814082864939487,10961192738449500980,18050954213591581151,2161166929936300061,16725792311499238600,3797388935248863051,6122055916056062779,13092072901230395472,16696830698373707703,8905217743304749296,9165948055971631155,2962803954917292732,4608577008705901023,13011426779554858485,17429693145994891636,3701267301878425885,532280054061892]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w4,w1,w51,w24,w3],[w4,w1,w502,w0,w2],[w4,w1,w0,w503,w2,w3],[w34,w4,w66,w0,w2,w3],[w17,w4,w1,w2,w59,w267],[w33,w17,w4,w1,w2,w11],[w7,w4,w1,w0,w2,w126],[w33,w17,w7,w4,w1,w2],[w504,w4,w1,w0,w2,w3],[w293,w1,w0,w2,w126,w3],[w29,w1,w0,w2,w126,w3],[w194,w29,w1,w0,w2,w3],[w38,w311,w1,w0,w2,w3],[w47,w38,w43,w1,w0,w3],[w22,w38,w43,w1,w0,w3],[w342,w43,w1,w0,w2,w3],[w43,w1,w204,w0,w2,w3],[w38,w43,w1,w6,w0,w3],[w38,w43,w1,w6,w3],[w38,w43,w1,w2,w3,w60],[w26,w38,w43,w1,w2,w3],[w43,w1,w6,w0,w3,w96],[w22,w43,w1,w0,w3,w96],[w43,w1,w13,w0,w2,w96],[w43,w1,w286,w0,w2,w3],[w43,w195,w1,w0,w2,w3],[w45,w43,w1,w6,w0,w3],[w22,w45,w43,w1,w0,w3],[w45,w43,w1,w13,w0,w2],[w26,w45,w43,w1,w0,w2],[w219,w10,w1,w0,w3],[w43,w1,w0,w80,w2,w3],[w43,w10,w0,w27,w2,w3],[w173,w43,w1,w0,w2,w3],[w54,w43,w10,w0,w2,w3],[w262,w10,w1,w0,w2,w3],[w43,w116,w1,w0,w2,w3],[w43,w1,w94,w0,w2,w3],[w4,w1,w286,w114,w2,w3],[w4,w1,w0,w343,w2,w96],[w4,w1,w0,w80,w2,w3],[w4,w195,w1,w114,w2,w3],[w26,w45,w4,w1,w114,w2],[w38,w4,w1,w238,w0,w3],[w4,w1,w204,w0,w2,w96],[w26,w38,w45,w4,w1,w2],[w287,w1,w204,w0,w2,w3],[w38,w287,w1,w2,w3,w60],[w26,w38,w7,w4,w1,w2],[w38,w4,w1,w505,w2,w3],[w506,w4,w1,w0,w2,w3],[w111,w4,w10,w1,w0,w3],[w45,w4,w1,w238,w0,w3],[w45,w4,w0,w21,w2,w3],[w45,w4,w1,w63,w0,w2],[w507,w89,w4,w1,w0,w3],[w89,w4,w1,w0,w508,w3],[w509,w89,w4,w1,w0,w3],[w89,w4,w510,w1,w0,w3],[w511,w89,w4,w1,w0,w3],[w89,w4,w512,w1,w0,w3],[w89,w4,w1,w13,w0,w3],[w56,w89,w4,w1,w0,w3],[w7,w4,w10,w24,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 128 [4290553049451797316,2159354935575381323,1004368245722231689,16353600618196085684,18066111968640557051,10511184595787761949,4501267782436629370,13028821196004683947,1571476964436376578,10511177209208320179,17491859868910157755,17523878822831684789,15644928184191756829,13353109074071638012,5790310374096714554,18088065446480295259,11021612168207265883,9]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_13 : List (List Nat) := [[w7,w4,w10,w24,w3],[w7,w4,w10,w13,w0,w36],[w4,w10,w1,w24,w13,w3],[w56,w4,w10,w1,w24,w3],[w4,w10,w1,w122,w24,w3],[w196,w4,w10,w1,w24,w3],[w4,w10,w1,w222,w0,w3],[w174,w4,w1,w6,w0,w3],[w174,w4,w1,w13,w0,w2],[w4,w10,w1,w6,w61,w3],[w4,w1,w6,w0,w239,w3],[w4,w1,w13,w0,w2,w239],[w4,w35,w10,w1,w6,w3],[w41,w4,w10,w0,w21,w3],[w4,w10,w6,w24,w21,w3],[w4,w1,w6,w0,w80,w3],[w4,w10,w6,w0,w27,w3],[w4,w116,w1,w6,w0,w3],[w240,w1,w238,w0,w3],[w22,w4,w1,w0,w80,w3],[w22,w4,w10,w0,w27,w3],[w22,w4,w116,w1,w0,w3],[w240,w1,w0,w80,w2,w3],[w29,w1,w0,w80,w2,w3],[w513,w1,w0,w80,w2,w3],[w514,w1,w0,w80,w2,w3],[w23,w1,w0,w80,w2,w3],[w29,w10,w0,w27,w2,w3],[w240,w10,w0,w27,w2,w3],[w235,w10,w0,w27,w2,w3],[w515,w10,w0,w27,w2,w3],[w23,w10,w0,w27,w2,w3],[w173,w516,w1,w0,w2,w3],[w54,w344,w10,w0,w2,w3],[w517,w116,w1,w0,w2,w3],[w240,w1,w94,w0,w2,w3],[w29,w1,w94,w0,w2,w3],[w518,w1,w94,w0,w2,w3],[w519,w1,w94,w0,w2,w3],[w23,w1,w94,w0,w2,w3],[w4,w1,w520,w0,w2,w3],[w4,w1,w0,w521,w2,w3],[w345,w4,w1,w0,w2,w3],[w4,w1,w24,w13,w2,w11],[w4,w1,w24,w0,w70,w3],[w4,w1,w122,w24,w2,w11],[w345,w4,w1,w24,w2,w3],[w4,w1,w24,w70,w3],[w197,w4,w1,w0,w2,w11],[w4,w1,w24,w522,w2,w3],[w147,w31,w1,w0,w36,w3],[w263,w31,w1,w0,w36,w3],[w523,w4,w31,w1,w0,w3],[w4,w31,w1,w24,w0,w3],[w4,w31,w1,w24,w3],[w7,w4,w1,w24,w13,w2],[w4,w1,w24,w212,w2,w3],[w7,w4,w1,w122,w24,w2],[w197,w7,w4,w1,w0,w2],[w4,w46,w24,w2,w3],[w4,w177,w24,w2,w3],[w4,w1,w24,w62,w3],[w56,w29,w1,w24,w2,w3],[w4,w102,w24,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_13 : LevelN true s16_T 5 s16_d_5_13 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 135 [8897872304143774788,3650441893125925113,16930235304704143483,14065270172742893487,3521616760790241079,13021823227215606965,8970314348274448320,17531310612268387086,11664106755586214796,11052479153557943485,16869908687751656521,17415946472858835407,17851637958943301532,17849941049128619926,4939071398048657324,10023758427889711289,1205827978043881]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_14 : List (List Nat) := [[w196,w29,w1,w24,w2,w3],[w197,w29,w1,w0,w2,w3],[w29,w1,w222,w0,w2,w3],[w54,w4,w1,w0,w2,w59],[w4,w1,w46,w0,w2,w59],[w89,w4,w1,w0,w87,w3],[w89,w4,w37,w1,w0,w3],[w28,w111,w4,w1,w0,w3],[w4,w1,w0,w143,w2,w11],[w7,w4,w1,w0,w143,w2],[w213,w7,w4,w1,w0,w2],[w29,w1,w6,w223,w0,w3],[w41,w4,w1,w223,w0,w3],[w29,w1,w0,w143,w2,w3],[w28,w281,w46,w0,w2,w3],[w220,w29,w1,w0,w2,w3],[w28,w29,w90,w0,w2,w3],[w28,w29,w1,w85,w0,w3],[w75,w346,w1,w0,w2,w3],[w241,w75,w1,w0,w2,w3],[w75,w224,w1,w0,w2,w3],[w75,w1,w288,w0,w2,w3],[w75,w1,w347,w0,w2,w3],[w75,w1,w0,w97,w2,w3],[w111,w75,w1,w0,w2,w3],[w4,w348,w1,w2,w3],[w4,w524,w1,w0,w2,w3],[w4,w1,w288,w87,w2,w3],[w4,w1,w0,w349,w2,w130],[w4,w1,w0,w97,w2,w3],[w4,w1,w0,w525,w2,w3],[w4,w37,w348,w1,w2,w3],[w4,w37,w31,w1,w0,w3],[w241,w4,w1,w0,w2,w130],[w4,w37,w1,w0,w70,w3],[w526,w4,w1,w0,w2,w3],[w4,w527,w1,w0,w2,w3],[w4,w1,w528,w0,w2],[w34,w4,w72,w0,w2,w3],[w4,w1,w0,w97,w2,w11],[w7,w4,w1,w0,w97,w2],[w529,w4,w1,w0,w2,w3],[w4,w1,w0,w530,w2,w3],[w249,w1,w0,w97,w2,w3],[w29,w1,w0,w97,w2,w3],[w23,w1,w0,w97,w2,w3],[w14,w23,w0,w27,w2,w3],[w111,w249,w1,w0,w2,w3],[w111,w29,w1,w0,w2,w3],[w111,w23,w1,w0,w2,w3],[w531,w4,w1,w0,w2,w3],[w4,w1,w0,w532,w2,w3],[w7,w4,w1,w242,w0,w2],[w71,w7,w4,w1,w2,w48],[w22,w71,w7,w4,w1,w2],[w4,w1,w242,w0,w2,w11],[w71,w4,w1,w2,w48,w11],[w22,w71,w4,w1,w2,w11],[w71,w29,w1,w2,w48,w3],[w7,w4,w175,w1,w0,w2],[w4,w175,w1,w0,w2,w11],[w92,w4,w1,w0,w533,w2],[w92,w4,w350,w1,w0,w2],[w92,w4,w1,w0,w2,w534]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_14 : LevelN true s16_T 5 s16_d_5_14 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 51 [10011602092416151731,12903361258998067681,8594107737917620402,6031640083487727094,4779599896203345]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_15 : List (List Nat) := [[w92,w4,w351,w1,w0,w2],[w92,w4,w1,w6,w0,w2],[w92,w4,w1,w0,w2,w48],[w22,w92,w4,w1,w0,w2],[w25,w92,w4,w1,w0,w2],[w23,w1,w0,w169,w2,w3],[w4,w1,w6,w0,w53,w2],[w23,w30,w0,w21,w2,w3],[w49,w4,w1,w6,w0,w11],[w127,w4,w1,w50,w0,w2],[w127,w4,w1,w13,w0,w2],[w127,w4,w1,w0,w20,w2],[w4,w86,w13,w0,w2,w11],[w4,w155,w13,w0,w2,w11],[w4,w1,w13,w0,w2,w269],[w22,w49,w4,w1,w0,w11],[w187,w4,w1,w0,w27,w2],[w7,w4,w1,w0,w535,w2],[w7,w4,w350,w1,w0,w2],[w7,w4,w1,w135,w73,w2],[w7,w4,w35,w1,w135,w2],[w7,w4,w1,w273,w0,w2],[w352,w7,w4,w1,w0,w2],[w7,w4,w1,w0,w2,w536],[w7,w4,w351,w1,w0,w2],[w7,w4,w1,w0,w91,w98],[w7,w4,w31,w1,w0,w91],[w199,w7,w4,w1,w0,w2],[w7,w4,w1,w0,w91,w48],[w25,w7,w4,w1,w0,w91],[w92,w4,w1,w0,w73,w2],[w92,w4,w35,w1,w0,w2],[w92,w4,w1,w0,w2,w98],[w92,w4,w31,w1,w0,w2],[w7,w4,w1,w0,w2,w270],[w226,w7,w4,w1,w0,w2],[w271,w7,w4,w1,w0,w2],[w77,w35,w1,w6,w2,w3],[w25,w77,w35,w1,w2,w3],[w137,w77,w1,w0,w2,w3],[w22,w77,w31,w1,w0,w3],[w77,w1,w0,w64,w2,w3],[w77,w123,w1,w0,w2,w3],[w103,w77,w1,w0,w2,w3],[w144,w77,w1,w0,w2,w3],[w7,w77,w1,w0,w62,w2],[w7,w77,w1,w63,w0,w2],[w4,w1,w6,w73,w98,w3],[w4,w1,w353,w73,w2,w3],[w4,w1,w0,w217,w98,w3],[w4,w1,w0,w64,w2,w3],[w137,w4,w1,w73,w2,w3],[w4,w31,w1,w6,w73,w3],[w7,w4,w1,w63,w73,w2],[w7,w4,w1,w0,w537,w2],[w4,w35,w31,w1,w6,w3],[w274,w4,w35,w1,w0,w2],[w25,w178,w35,w1,w2,w3],[w7,w4,w538,w1,w0,w2],[w7,w4,w35,w1,w63,w2],[w25,w29,w35,w1,w2,w3],[w7,w4,w1,w0,w62,w98],[w7,w4,w1,w0,w2,w539],[w26,w137,w7,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_15 : LevelN true s16_T 5 s16_d_5_15 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 61 [1005905667334148219,17923471890332023763,18122766907671492796,16509632944701736960,13020949972873096005,16509622517396321204,332885]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_16 : List (List Nat) := [[w275,w4,w31,w1,w0,w2],[w22,w178,w31,w1,w0,w3],[w7,w4,w540,w1,w0,w2],[w7,w4,w31,w1,w0,w62],[w137,w147,w1,w0,w2,w3],[w22,w147,w31,w1,w0,w3],[w4,w31,w1,w541,w0,w3],[w22,w263,w31,w1,w0,w3],[w22,w29,w31,w1,w0,w3],[w178,w1,w0,w64,w2,w3],[w4,w1,w50,w0,w64,w2],[w84,w4,w1,w0,w64,w2],[w29,w1,w0,w64,w2,w3],[w23,w1,w0,w64,w2,w3],[w4,w1,w13,w0,w64,w2],[w26,w4,w1,w0,w64,w2],[w4,w1,w0,w53,w64,w2],[w4,w1,w0,w64,w20,w2],[w32,w4,w1,w0,w64,w2],[w7,w4,w50,w0,w21,w2],[w7,w23,w0,w21,w2,w3],[w7,w542,w4,w0,w21,w2],[w7,w4,w13,w0,w21,w2],[w7,w4,w0,w21,w20,w2],[w34,w7,w4,w50,w0,w2],[w84,w34,w7,w4,w0,w2],[w7,w543,w4,w0,w2,w3],[w34,w7,w4,w13,w0,w2],[w26,w34,w7,w4,w0,w2],[w34,w7,w4,w0,w20,w2],[w32,w34,w7,w4,w0,w2],[w33,w7,w4,w1,w6,w2],[w49,w7,w4,w1,w6,w0],[w7,w4,w231,w6,w0,w2],[w7,w4,w1,w6,w63,w2],[w7,w4,w1,w6,w0,w62],[w178,w123,w1,w0,w2,w3],[w544,w123,w1,w0,w2,w3],[w545,w123,w1,w0,w2,w3],[w29,w123,w1,w0,w2,w3],[w103,w178,w1,w0,w2,w3],[w103,w546,w1,w0,w2,w3],[w103,w547,w1,w0,w2,w3],[w103,w29,w1,w0,w2,w3],[w103,w4,w1,w13,w0,w2],[w26,w103,w4,w1,w0,w2],[w22,w49,w7,w4,w1,w0],[w22,w7,w4,w1,w0,w62],[w144,w178,w1,w0,w2,w3],[w144,w29,w1,w0,w2,w3],[w33,w25,w7,w4,w1,w2],[w25,w7,w4,w1,w63,w2],[w7,w354,w1,w0,w62,w2],[w33,w7,w236,w1,w0,w2],[w276,w4,w0,w21,w2,w3],[w170,w4,w1,w0,w2,w3],[w170,w4,w0,w21,w2,w3],[w170,w4,w0,w2,w3],[w548,w4,w1,w0,w2,w3],[w4,w1,w0,w53,w21,w2],[w33,w4,w1,w21,w2,w3],[w314,w4,w1,w0,w2,w3],[w4,w355,w0,w21,w2,w3],[w4,w1,w6,w24,w18,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_16 : LevelN true s16_T 5 s16_d_5_16 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 97 [12817090244158927327,18289061976554020344,14480683558143118109,16125407849401486735,17074939585143308113,13749373522301878781,17849559391063619973,13021230033156972472,9024084402006639795,1246404133901352911,5731806517275626353,7347386359180122888,51220273239]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_17 : List (List Nat) := [[w549,w1,w0,w21,w2,w3],[w34,w47,w4,w0,w2,w134],[w34,w47,w4,w0,w53,w2],[w4,w1,w0,w53,w2,w65],[w84,w4,w1,w0,w53,w2],[w29,w1,w6,w0,w53,w2],[w23,w1,w6,w0,w53,w2],[w47,w4,w1,w0,w53,w2],[w4,w1,w6,w53,w73,w2],[w118,w4,w1,w6,w53,w2],[w4,w1,w6,w0,w53,w98],[w142,w4,w1,w6,w0,w53],[w34,w170,w4,w0,w2,w3],[w34,w4,w277,w0,w2,w3],[w34,w190,w4,w0,w2,w3],[w34,w4,w102,w0,w2,w3],[w34,w4,w125,w0,w2,w3],[w550,w4,w1,w0,w2,w3],[w34,w4,w46,w0,w2,w3],[w551,w4,w1,w0,w2,w3],[w34,w4,w44,w0,w2,w3],[w190,w4,w1,w50,w0,w2],[w261,w4,w1,w0,w2],[w41,w261,w4,w1,w0,w2],[w55,w4,w86,w0,w2,w3],[w4,w155,w0,w27,w2,w3],[w4,w552,w1,w0,w2,w3],[w4,w1,w46,w0,w2,w110],[w4,w1,w0,w553,w2,w3],[w22,w4,w1,w0,w132,w3],[w554,w4,w1,w0,w2,w3],[w4,w555,w1,w0,w2,w3],[w22,w4,w243,w1,w0,w3],[w4,w556,w1,w0,w2,w3],[w4,w1,w44,w0,w104,w2],[w4,w356,w0,w27,w2,w3],[w4,w1,w0,w132,w101,w3],[w557,w1,w0,w27,w2,w3],[w4,w1,w0,w232,w101,w3],[w55,w357,w4,w0,w2,w3],[w54,w312,w1,w0,w2,w3],[w558,w1,w46,w0,w2,w3],[w559,w1,w0,w62,w2,w3],[w560,w1,w90,w0,w2,w3],[w23,w1,w0,w150,w2,w3],[w358,w1,w201,w0,w2,w3],[w236,w1,w117,w0,w2,w3],[w341,w1,w117,w0,w2,w3],[w33,w4,w243,w1,w0,w3],[w23,w1,w117,w0,w2,w3],[w282,w227,w1,w0,w2,w3],[w561,w1,w44,w0,w2,w3],[w284,w202,w1,w0,w2,w3],[w4,w1,w63,w0,w132,w3],[w285,w229,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_17 : LevelN true s16_T 5 s16_d_5_17 := levelStep_fast (nl := 242) (nx := s16_x_4) (decHints s16_P 122 [16070464009680210717,2157360689538860737,12707874982831710092,13969981004982893559,5799543371276754421,13225790483192940624,2644659441918828456,8323975647264551858,12754206723409098694,13192364621399421108,17345520830448211120,3653466802208091165,16117093662986060255,12766422135953734849,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := ((((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ s16_d_5_3)) ++ ((s16_d_5_4 ++ s16_d_5_5) ++ (s16_d_5_6 ++ (s16_d_5_7 ++ s16_d_5_8)))) ++ (((s16_d_5_9 ++ s16_d_5_10) ++ (s16_d_5_11 ++ s16_d_5_12)) ++ ((s16_d_5_13 ++ s16_d_5_14) ++ (s16_d_5_15 ++ (s16_d_5_16 ++ s16_d_5_17)))))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 s16_l_5_1) (LevelN_append s16_l_5_2 s16_l_5_3)) (LevelN_append (LevelN_append s16_l_5_4 s16_l_5_5) (LevelN_append s16_l_5_6 (LevelN_append s16_l_5_7 s16_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_9 s16_l_5_10) (LevelN_append s16_l_5_11 s16_l_5_12)) (LevelN_append (LevelN_append s16_l_5_13 s16_l_5_14) (LevelN_append s16_l_5_15 (LevelN_append s16_l_5_16 s16_l_5_17)))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 1143 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w264,w12,w1,w0,w2,w3],[w315,w12,w1,w0,w2,w3],[w265,w12,w1,w0,w2,w3],[w316,w12,w1,w0,w2,w3],[w12,w9,w1,w0,w2,w3],[w12,w1,w0,w16,w2,w3],[w19,w12,w1,w0,w2,w3],[w17,w12,w1,w0,w2,w3],[w12,w10,w1,w0,w2,w3],[w12,w10,w1,w0,w3],[w28,w12,w1,w0,w3],[w12,w30,w1,w0,w2,w3],[w12,w1,w0,w2,w3,w11],[w39,w12,w1,w0,w2,w3],[w7,w12,w1,w0,w2,w3],[w12,w1,w6,w0,w2,w3],[w12,w1,w0,w48,w3],[w25,w12,w1,w0,w2,w3],[w25,w12,w1,w0,w3],[w12,w1,w13,w0,w2,w3],[w12,w1,w0,w2,w3,w60],[w26,w12,w1,w0,w2,w3],[w56,w12,w1,w0,w2,w3],[w12,w1,w0,w20,w2,w3],[w32,w12,w1,w0,w2,w3],[w57,w5,w1,w0,w2,w3],[w58,w5,w1,w0,w2,w3],[w7,w5,w9,w0,w2,w3],[w5,w9,w1,w6,w0,w2,w3],[w5,w9,w1,w6,w2,w3],[w22,w5,w9,w1,w0,w2,w3],[w25,w5,w9,w1,w2,w3],[w5,w9,w1,w13,w0,w2,w3],[w26,w5,w9,w1,w0,w2,w3],[w5,w9,w1,w0,w20,w2,w3],[w5,w9,w1,w0,w2,w3,w106],[w32,w5,w9,w1,w0,w2,w3],[w67,w5,w9,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1042 [12884929663288176691,13308470595410931888,11671464582772371632,11957069324575518903,16086509671417066243,13200948479095648736,13200247539639760368,827324446715227904,824353013323839327,835976690997966622,15419268974670557367,2237016464101134455,1012026445462024380,49740856894079159,15195345225393374987,17009145196068253709,4485536793981150704,166879463956542963,3149770957731755,17582001255387836464,807031601387014703,504596941885797131,17005715338437853952,296956856242278047,18559974787129088,804727192487395407,12947690612885793550,14898557769409556704,18099685634437297406,265777297703842628,17005786544251199499,12733679459726538480,4251462919615723376,824359991560375040,6121640724110639287,16155221151187137903,5751930632284790970,1227863188254521078,504597497447985888,17005603458837841423,6845491087876321024,13745187321331547852,18356931565911536624,18358835280065064032,8064960440628593558,49539647105888443,17325359926335438855,16135339778420773328,1662022923701384721,12644048588041424876,15060273513140117689,15274978044662585303,18356931599468921935,9153556689465602022,795794852354767537,15778084421307925299,8300993980482446327,2164877787524298732,821077844580774067,16354944299600896798,12948897742103908831,4522470765290479360,4566424670499946159,13189759847306932407,3473172734227493680,824355420028057422,18303155681381789879,824459877584498538,13790617992951967927,8018362608433348352,2159231924570127094,2440804908464475042,3707360879905091132,4405047311335771915,14065852271667846640,17037999132955319870,1377521201398418955,13898318214942605548,6265405465118760830,17020207122513577551,3688504384104640691,17739453608311878411,12732714846278312822,8001620027101012147,8578007304060209146,50581592291618315,8444775999557583863,2164842797900988211,1012033430805725367,76336076716441659,16197749311800414896,266015539614482289,795777390097903633,12771974476336147975,3854805024681960434,15276224500274892803,17834087343843184647,810660041026457524,8902362140396232183,4014886771551089531,8866192915406305203,3689557397702667252,2157236388884726239,6715769189593231460,8067621710745547572,1226807986099002929,612339949101035819,5698162976641602033,3104962747578834699,4746531272319241295,17300788060442230540,95102408337592548,10732285166476834800]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w5,w0,w16,w2,w36,w3],[w28,w5,w0,w16,w2,w3],[w5,w0,w16,w2,w3,w11],[w39,w5,w0,w16,w2,w3],[w5,w1,w0,w18,w2,w3],[w5,w1,w0,w18,w3],[w179,w5,w1,w0,w3],[w5,w1,w0,w120,w2,w3],[w5,w1,w0,w16,w20,w2,w3],[w67,w5,w1,w0,w16,w2,w3],[w5,w1,w0,w100,w2,w3],[w5,w1,w0,w2,w151],[w5,w1,w0,w40,w2,w3],[w5,w1,w0,w40,w2],[w19,w5,w0,w2,w36,w3],[w19,w5,w0,w2,w3,w11],[w19,w5,w1,w6,w2,w3],[w19,w5,w1,w0,w20,w2,w3],[w19,w5,w1,w0,w2,w3,w106],[w32,w19,w5,w1,w0,w2,w3],[w67,w19,w5,w1,w0,w2,w3],[w17,w183,w1,w0,w2,w3],[w47,w5,w1,w0,w2,w3],[w17,w5,w1,w0,w2,w124,w3],[w17,w5,w1,w51,w0,w2,w3],[w5,w1,w51,w0,w2,w3],[w128,w5,w1,w0,w2,w3],[w5,w1,w66,w0,w2,w3],[w17,w5,w30,w0,w2,w3],[w17,w7,w5,w0,w2,w3],[w17,w5,w1,w6,w0,w2,w3],[w22,w17,w5,w1,w0,w2,w3],[w17,w5,w1,w13,w0,w2,w3],[w17,w5,w1,w0,w20,w2,w3],[w67,w17,w5,w1,w0,w2,w3],[w38,w5,w1,w0,w2,w3],[w45,w5,w1,w0,w2,w3],[w5,w10,w1,w6,w0,w3],[w22,w5,w10,w1,w0,w3],[w5,w10,w1,w13,w0,w2,w3],[w5,w10,w1,w0,w2,w3,w60],[w26,w5,w10,w1,w0,w2,w3],[w56,w5,w10,w1,w0,w2,w3],[w5,w30,w0,w2,w36,w3],[w7,w5,w0,w2,w36,w3],[w5,w1,w24,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 993 [1122523305829416975,4742823060405547008,2233797166361478292,17294060033616715521,18433548963778920465,17374680619814483729,1006495091411698957,4806436451107472597,15321051504581755947,71305498048015887,3110748321928382724,3528345677953481395,15510458359448826851,238267982449952513,6879656010633700099,5636907903676494640,5656375961888875387,4346500828151105865,16190971853550071987,12890227139537449777,4692255615735247802,12989499714068287275,8120186610824253666,12390516312786394931,5899446629271728939,436269236752155663,8277681002130747487,12683230566672265696,16278813770326913298,1288906997669884163,16211252301065289822,3130378326577202,3111478479586598699,12781044161487244043,229121384238902786,6786924745601352176,8088465737988083499,439469375242736,17298117192870462495,263948170698496,9363740090378046797,14987984988733437136,13784810706693793268,16084521407864952028,5710065917540121441,17849027407807202097,16069749134626552641,14695343383487647329,2157232046690296817,17299275132827618583,13074476405018792187,9736205158538333952,2158350135186162353,12335522745547617431,2122401795722148080,3103309395735616836,18273106937830601867,12042047812153602228,12882347699676142859,17431089426250283891,3478007467058689882,3137028904807252995,2245960256616199183,3521566605550072501,12338617992038917365,4833227411765223647,16336538315903799339,1847584177475094928,1239616003779788801,1244256839589033009,1004307335273832260,17954993411812773842,3966399139717757244,12700422657204554500,12754496212775268538,2157985499618013250,799421864395060232,16069830691251192287,12685145124229068128,3103309392032695219,6349503118136505056,12947867700712341983,3132286471200837891,2199038005741329,8589335850884652843,3982083054619453228,16077300344736412787,3966276333727693185,3692401505032942347,12766309121620471571,2158162041321823730,15572867828803506264,2270340950878187703,2157620174333079856,17381373394525483144,8072984428264030306,10561468417471103120,5124603861264306185,6880818595639596049,673602554228236100,809411029926975440,132453627098696507,17298179937785298959,12997134665997857848,16191198304221016240,2412189352271345]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w5,w1,w24,w2,w3],[w180,w5,w1,w2,w3],[w5,w1,w13,w0,w2,w36,w3],[w56,w5,w1,w0,w2,w36,w3],[w5,w1,w0,w2,w205,w3],[w5,w1,w152,w0,w2,w3],[w5,w1,w0,w2,w172],[w5,w1,w0,w2,w59,w3],[w5,w1,w0,w2,w59],[w28,w7,w5,w0,w2,w3],[w28,w5,w1,w6,w0,w3],[w28,w5,w1,w13,w0,w2,w3],[w28,w5,w1,w0,w2,w3,w60],[w26,w28,w5,w1,w0,w2,w3],[w28,w56,w5,w1,w0,w2,w3],[w14,w268,w1,w0,w2,w3],[w14,w5,w1,w0,w87,w2,w3],[w14,w5,w37,w1,w0,w2,w3],[w5,w37,w1,w0,w2,w3],[w113,w5,w1,w0,w2,w3],[w5,w1,w72,w0,w2,w3],[w14,w5,w1,w13,w0,w2,w3],[w56,w14,w5,w1,w0,w2,w3],[w71,w5,w1,w0,w2,w3],[w138,w5,w1,w0,w2,w3],[w5,w30,w1,w6,w0,w2,w3],[w5,w30,w1,w0,w2,w48,w3],[w22,w5,w30,w1,w0,w2,w3],[w25,w5,w30,w1,w0,w2,w3],[w5,w1,w6,w0,w2,w3,w11],[w5,w1,w0,w2,w48,w3,w11],[w22,w5,w1,w0,w2,w3,w11],[w25,w5,w1,w0,w2,w3,w11],[w5,w1,w13,w0,w2,w11],[w5,w1,w61,w0,w2,w3],[w5,w1,w0,w20,w2,w11],[w5,w1,w0,w70,w2,w3],[w5,w1,w135,w0,w2,w3],[w5,w1,w0,w91,w2,w3],[w39,w5,w1,w6,w0,w2,w3],[w39,w5,w1,w0,w2,w48,w3],[w39,w22,w5,w1,w0,w2,w3],[w39,w25,w5,w1,w0,w2,w3],[w7,w5,w1,w0,w73,w2,w3],[w7,w5,w35,w1,w0,w2,w3],[w5,w35,w1,w0,w2,w3],[w7,w5,w1,w0,w2,w98,w3],[w7,w5,w31,w1,w0,w2,w3],[w5,w31,w1,w0,w2,w3],[w7,w5,w1,w6,w0,w2,w3],[w7,w5,w1,w0,w2,w48,w3],[w22,w7,w5,w1,w0,w2,w3],[w25,w7,w5,w1,w0,w2,w3],[w7,w5,w1,w13,w0,w2],[w26,w7,w5,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 995 [2158486315024976651,2164959334189988761,813214144012033529,844739362985991966,16360220900950270750,1004831258071654579,17343558657909916774,3509219142066489629,4076284835880866271,809252906259421963,1410518573099598094,16611078106558480,5052118791741451,1237136058118851824,16216175834137561899,16191532810677190658,88686267251842577,17950771056281190702,797895392793260723,14844145897222365361,4187770005572230667,1229564190715153195,17333230238435692288,10304373584070516497,808351975743223769,831510000903598859,17590509955139186867,16695159907983646588,13411139358808578289,12173384782837387952,3448101385904386353,2157518465402003213,3533864463811674379,2157344026655333873,17343677736403677243,4661424282460441373,10706182264888603103,17343374262232789168,4309682005354699549,13381241644049496900,2292878732283738296,1346632381931129613,3418996826432619185,8266271213256131251,12876555781779430955,14271339187693894547,3119375582585623225,16100617913677460267,3477540371879345504,665378317573665247,13186557306415546539,2157224406482120880,12876562984800084160,17525495166751977475,8070497884983839517,650685151736524800,17562051209403543703,833179741808767180,10392354923034425600,16209071744770645488,13969903749795307268,18360909801031165424,3536664771448210445,823065752893768159,6980317798648110865,1413037304205549055,8937127338700447217,8858834587656896991,13969898595936284971,16129907121473747981,17559837390059470529,10876440974996486976,4679470769621110257,13195006483135379392,2000125338471985328,17487806824062500638,2161040706633514996,12758892438729199901,17430948654402190195,2158196476214276534,12698882219098207037,3315123215288954883,795854077007233455,16147425582336663063,6709786532392431636,12724840580796870167,9015627223383535799,15122833363402363359,17436540324370385689,5574830678101572893,17366637745206930253,4263572944832345064,10011757329649439665,13198690416508139583,18217587450858991792,17801369833131728157,860452522674098330,3116772531723316011,8264863366058850107,3965156787530592030,8358980160982949363,3128923309045839687,850368836081344991,17378151757640921847,16641330446863124237,2157419020828941808,12772213911381019454,9009169381456553970,4551749727051193843,3320982474029391664,11885301452466303024,9163420824889872171,3103447390902758647,9087691473479459295,3321653073393287905,17986056900617113907,108]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w7,w5,w1,w0,w20,w2],[w32,w7,w5,w1,w0,w2],[w5,w1,w6,w0,w21,w2,w3],[w5,w1,w0,w21,w2,w3],[w5,w6,w0,w21,w2,w3],[w5,w0,w21,w2,w3],[w34,w5,w1,w6,w0,w2,w3],[w34,w5,w6,w0,w2,w3],[w34,w5,w0,w2,w3],[w5,w1,w50,w0,w2,w3],[w5,w1,w6,w0,w2,w3,w65],[w41,w5,w1,w6,w0,w2,w3],[w41,w5,w1,w0,w2,w3],[w5,w1,w6,w13,w0,w2,w3],[w26,w5,w1,w6,w0,w2,w3],[w198,w1,w0,w2,w3],[w206,w5,w1,w0,w2,w3],[w5,w1,w0,w2,w225,w3],[w79,w1,w0,w2,w3],[w5,w1,w86,w0,w2,w3],[w5,w1,w0,w2,w110,w3],[w22,w5,w1,w13,w0,w2,w3],[w26,w22,w5,w1,w0,w2,w3],[w5,w1,w93,w0,w2,w3],[w5,w1,w0,w104,w2,w3],[w5,w1,w13,w0,w27,w2,w3],[w5,w1,w0,w27,w2,w3],[w5,w13,w0,w27,w2,w3],[w5,w0,w27,w2,w3],[w55,w5,w1,w13,w0,w2,w3],[w55,w5,w13,w0,w2,w3],[w55,w5,w0,w2,w3],[w5,w1,w13,w0,w2,w101,w3],[w49,w5,w1,w13,w0,w2,w3],[w49,w5,w1,w0,w2,w3],[w5,w221,w0,w2,w3],[w54,w5,w1,w0,w2,w3],[w54,w5,w0,w2,w3],[w5,w1,w0,w129,w2,w3],[w76,w1,w0,w2,w3],[w5,w1,w46,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 953 [795777041114530529,17329721566717481259,13247288483011350468,2168377191016832498,805601937685606656,15677645032815268107,5257599963432278199,1099389252089707767,16090474175542792003,5124618908744303425,810846483163512788,1237135574939467952,3349789136351520555,16275861132243695613,17430901933146512892,17514442879894878076,15669201193770937885,11033245768513080700,17869439961022861124,18252947934030724637,815107102346921311,8871842711630449459,18066044184333646064,17428784837060319224,8133350776857632242,8426762081929211509,337778180036620767,2266402268438847563,2157540258591752692,12876951818163265407,12971131599234757554,13659183485390102002,1005062166636786354,16280841507032660343,17561552959479538143,12758891444148317153,17892768273573024048,17542287947043908577,16118134537839443485,17801369302802283505,10624187994431803165,3696111630180413919,6787966095995057331,17929357800464391691,12338369707817250333,1237083281510576179,10426028726066787115,230593099119962932,1383470481781238532,16191760843969442059,807185779975566512,17524985951519718158,17429134525367842589,16275917922529042376,17572797201354272948,13380398670842949405,1011977738064748729,229880411830947732,4254507033516773675,2157980960623901451,2157982411838401388,4463594025830658559,17294630927869874443,1810185378767507501,17582861134401298187,12336274112360214301,3689607230777899699,3116498646825453895,12624499273811307281,1349322727617725246,13198699693677425427,13601397726757384882,17122597741502607618,13267026926649493439,8074974718772677876,8953422910114237195,12879967425305316907,206931408405343122,3133426906308670134,16335092147025993486,3101852971216852928,14141533589630328537,13240586063362072055,10389228746777475474,3549603496036221620,1350448627529559536,15861101808657116657,10884622714686795819,3120197583055483327,3110773679021753055,16162016841724768687,12663873610464358511,13030271282477805041,17555627225696752306,3143563074538029101,17799034633421109003,4628424138064375853,3112289893616922884,13970016244736321323,3110615349426265598,15140528965482007313,783941009723491041,2158136915131056179,11664126780103340514,3311304825604530510,16099860564094612688,4286884867145080609,14948577474469835699,18179643101476372025,16069175522147622707,3320207499528749330,18007676066189537823,2159442895014796061,7931734028677149647,9156243489340389423,8264110947223532617,504630027]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w5,w1,w0,w62,w2,w3],[w5,w1,w90,w0,w2,w3],[w5,w1,w85,w0,w2,w3],[w5,w1,w0,w20,w2,w74,w3],[w5,w1,w0,w2,w74,w3],[w181,w5,w1,w0,w20,w2,w3],[w5,w1,w0,w20,w2,w289,w3],[w33,w5,w1,w0,w20,w2,w3],[w33,w5,w1,w0,w2,w3],[w215,w1,w0,w2,w3],[w105,w5,w1,w0,w2,w3],[w5,w1,w121,w0,w2,w3],[w5,w1,w44,w0,w2,w3],[w5,w44,w0,w2,w3],[w5,w136,w0,w2,w3],[w5,w1,w63,w0,w2,w3],[w145,w1,w0,w2,w3],[w5,w1,w99,w0,w2,w3],[w5,w1,w119,w0,w2,w3],[w15,w1,w0,w324,w2,w3],[w15,w325,w1,w0,w2,w3],[w15,w1,w0,w2,w3,w272],[w15,w203,w1,w0,w2,w3],[w15,w1,w0,w16,w2,w3],[w17,w15,w1,w0,w2,w3],[w15,w10,w0,w2,w3],[w14,w15,w1,w0,w2,w3],[w14,w15,w0,w2,w3],[w15,w1,w0,w2,w3,w11],[w7,w15,w1,w0,w2,w3],[w15,w1,w6,w0,w2,w3],[w15,w1,w6,w0,w3],[w22,w15,w1,w0,w3],[w25,w15,w1,w0,w2,w3],[w15,w1,w13,w0,w2,w3],[w15,w1,w0,w2,w3,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1007 [8340516132141611793,1698987387842060062,3312178857112035807,16085374299941495104,13186838961512657713,13453152771950461104,3312186640669293363,3536252724490301489,1170420451928779571,3121838008369359627,3118559076033624334,792916333117497118,2247545459785861905,17560294379129744889,17735018299825021229,3542972829114514273,16582019816870710035,18068267939748060656,8619359661279090717,3317828087222184747,16077306073145281339,16221415627143748417,3694887982437884081,810102622589031135,12758892034298786059,12758147142606590224,16071678971647751168,806459617536379666,3599749439723279115,18155387721896369215,3729312483329430644,2266189624351850612,2246765559967588211,15309108620836285939,5439811227653103943,207538445996804881,16247368579148865902,4031250115968234423,1273988666594691569,5407434980892029739,1011967610218810891,17662538647556983611,17017728650484510927,3165164308066413548,4470838145312312843,1359853076358044916,804755834814874431,4624646215575509774,1372203186416025408,3110592110224550705,9815386206778080,12912665222325142448,3311160623464123897,12682189328042476306,12731880312203641785,225988726061411833,76571862949141248,12698744240168012800,10115698263536623363,12731933103937233631,9815342649966777,16085450747496106416,795900742579991074,11210072931456516251,16184700875463860959,16069691194102308146,16083251527247924258,17553636290340978210,17293878658032927533,3310764609615106861,949701187967159347,446664861409083440,16607587037819615,16112505118807547963,11758328778062870834,13633205051386966751,17296930891439386809,3310161337773134637,11181875212025892083,12682228007453208048,17456760302151335936,16193172134499660845,1762377372721008,698203275202407927,11212566351388389531,11830385861786798859,11172194567509983967,17321117670385451019,630504034501944109,4818821012483399564,5971554041173244111,3250204240115905,3665658298516067039,12735954205746787123,3310146902407065072,16068997411797663954,3312488645628130898,12696690983565451157,17324536995503840009,11173003047858128173,11183614325253812959,17926804072563936011,16085081855710455085,12912835007444795218,13383977773296922105,2512897825637511993,12854082008295274933,16103521498034482679,5971627782151059250,17681940579521456566,17547763538634696237,13380398700102391341,5832699937660973242,12914550440687541003,16139637922990109417,4207170696293367362,7124413383293231839,17549460189100585020,3880619309498881581,7124416643223231387,16096478531590217486,17524314357228309026,16137573913367388973,12735426439574767698,3312506236704337392,17307352279678501798,3504976966914610989,16077350130787233264,11182634912607843186,12831]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w26,w15,w1,w0,w2,w3],[w56,w15,w1,w0,w2,w3],[w15,w1,w0,w20,w2,w3],[w32,w15,w1,w0,w2,w3],[w57,w8,w1,w0,w2,w3],[w58,w8,w1,w0,w2,w3],[w8,w9,w1,w6,w0,w3],[w8,w9,w1,w6,w2,w3],[w8,w9,w1,w6,w3],[w22,w8,w9,w1,w0,w3],[w25,w8,w9,w1,w2,w3],[w8,w9,w1,w0,w20,w2,w3],[w32,w8,w9,w1,w0,w2,w3],[w211,w1,w0,w2,w3],[w14,w8,w1,w0,w16,w2,w3],[w8,w1,w0,w16,w2,w3,w11],[w7,w8,w1,w0,w16,w2,w3],[w8,w1,w0,w18,w2,w3],[w8,w1,w0,w18,w3],[w8,w1,w0,w120,w2,w3],[w8,w1,w0,w16,w20,w2,w3],[w32,w8,w1,w0,w16,w2,w3],[w8,w1,w0,w100,w2,w3],[w8,w1,w0,w100,w3],[w8,w1,w0,w2,w151],[w8,w1,w0,w40,w2,w3],[w8,w1,w0,w40,w2],[w19,w8,w1,w6,w2,w3],[w19,w8,w1,w6,w3],[w19,w8,w1,w0,w20,w2,w3],[w32,w19,w8,w1,w0,w2,w3],[w17,w133,w1,w0,w2,w3],[w133,w1,w0,w2,w3],[w47,w8,w1,w0,w2,w3],[w8,w1,w51,w0,w2,w3],[w128,w8,w1,w0,w2,w3],[w17,w8,w1,w0,w2,w3,w153],[w17,w8,w1,w66,w0,w2,w3],[w8,w1,w66,w0,w2,w3],[w17,w14,w8,w1,w0,w2,w3],[w17,w8,w1,w0,w2,w3,w11],[w17,w7,w8,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 947 [14467377156540201152,9740713641821077512,12734151214023871628,3312609808507940336,16108448076795142066,4092473398833051986,3310990402082769091,801130574175723447,17575066637413856155,14136233200318493616,1851149874116477667,17811156652432399259,12989190134719262192,15361209137867599353,10131961364399795699,13380207191442459547,17525969657845903369,11173745185686038573,11170666483189517342,4272591390867393420,12759454215624393248,1977562923552931842,1950387397195399227,3310673883312890411,3310904057161506616,10033516074415350616,3312598499052981026,10031971248429042488,10055266363856599219,10025497318840736563,1953290163916053282,8659843424685339515,13237094752043119387,4013704764267920183,13308852855846941563,9812771535838558136,9430409107775126395,12865415980681918649,4085679324508402152,10030418531785075595,6715772705694658995,1667088785724357299,1160665223645028139,230722036139655903,3797065872967742267,3310316192030273566,12819980003499176136,2512765771402048266,17350168075343207180,12795534891028576301,3311009121669033462,16074212061782945849,13499871924865404194,4265950351504388395,13455263974300531531,2317079929854800439,16969201841578130992,12913147121714983651,10583302871182097076,3312311295327043254,8731907030324028249,12914919852309294583,10583225014496703283,3972785229949571762,7724440351355285683,10583198611622720115,12949172397134164155,16366962717289896708,916424742650687490,2536157573703289758,978089795225875171,16230464951104758142,1360187144014114821,8224334756902461456,16153260872122182400,3130268612634215869,2539664169288831711,12747362550322967090,16125994083200515260,11736155758905831842,3311807869392490034,11736198307375144762,11736146532317031174,2344737065211715344,4251426833084636951,16076473649965236275,12744343251443628450,12914925945785353649,16840289072271014665,698087641973372080,11225835533113356443,1959544793788687071,12949834970753526195,8264407370297764723,8624877864882352863,12840571167090379547,2194580452181490547,8080028495563665970,11181095488951751351,12876933912910834446,17667866714679943857,11736252583791768365,17419539488099647433,16076490652763793965,11185704778337219168,198055988114303787,12889068124156112913,11183043822355164656,16092256409638459168,17514828779333159842,1347450585782182701,4264331264424861489,56386067248]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w17,w8,w1,w6,w0,w3],[w22,w17,w8,w1,w0,w3],[w17,w8,w1,w0,w20,w2,w3],[w32,w17,w8,w1,w0,w2,w3],[w38,w8,w1,w0,w2,w3],[w45,w8,w1,w0,w2,w3],[w8,w10,w1,w6,w0,w3],[w8,w10,w1,w13,w0,w2,w3],[w8,w10,w1,w0,w2,w3,w60],[w26,w8,w10,w1,w0,w2,w3],[w56,w8,w10,w1,w0,w2,w3],[w14,w8,w1,w0,w87,w2,w3],[w14,w8,w37,w1,w0,w2,w3],[w8,w37,w1,w0,w2,w3],[w113,w8,w1,w0,w2,w3],[w14,w8,w1,w0,w2,w3,w130],[w14,w8,w1,w72,w0,w2,w3],[w8,w1,w72,w0,w2,w3],[w14,w8,w1,w0,w2,w3,w11],[w14,w7,w8,w1,w0,w2,w3],[w14,w8,w1,w6,w0,w3],[w14,w8,w1,w13,w0,w2,w3],[w14,w8,w1,w0,w2,w3,w60],[w26,w14,w8,w1,w0,w2,w3],[w56,w14,w8,w1,w0,w2,w3],[w14,w8,w1,w0,w20,w3],[w71,w8,w1,w0,w2,w3],[w138,w8,w1,w0,w2,w3],[w8,w30,w1,w6,w0,w2,w3],[w8,w30,w1,w6,w0,w3],[w22,w8,w30,w1,w0,w3],[w25,w8,w30,w1,w0,w2,w3],[w189,w1,w0,w2,w3],[w8,w1,w6,w0,w2,w3,w11],[w8,w1,w6,w0,w3,w11],[w22,w8,w1,w0,w3,w11],[w25,w8,w1,w0,w2,w3,w11],[w8,w1,w13,w0,w2,w11],[w8,w1,w61,w0,w2,w3],[w8,w1,w0,w20,w2,w11],[w8,w1,w0,w70,w2,w3],[w8,w1,w135,w0,w2,w3],[w8,w1,w0,w91,w2,w3],[w8,w1,w0,w91,w3],[w39,w8,w1,w6,w0,w2,w3],[w39,w8,w1,w6,w0,w3],[w39,w22,w8,w1,w0,w3],[w39,w25,w8,w1,w0,w2,w3],[w7,w82,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1085 [2489151653498796211,3312598499122711435,16767804882478297867,4231328160581104432,10033520463125352075,3311020035307649203,12734412495533060995,3310457104580589234,12322327627073433931,2849371326718360320,6570191865926591115,16102820247521243616,12947867700712027826,8224331252739739939,13526476677718586080,12941998664272522738,6598668421024036730,13200956003473660763,14365125982677072056,8897836844867313526,698866127091995426,3310480712862445867,13487701511864447923,12889038917131251184,16073826195932786717,17381396740520741042,6065770026180006701,16139624794010219015,2277479643188692546,8575452424186310141,17487779375759433867,3312269003247577133,3115113306381585403,3128641899534683723,3665774733605673779,1728286830525330111,6980345365887377195,1006308793819540251,12876137765376548790,3687088119962800658,14034024765338034203,1309171100323771060,2827185216506047986,17807403535878459947,13175763622084682797,13308189883930653562,7818164151325504376,3759935839961624055,8897829117749844891,14041989654164404002,8105403977952078710,11830385312021967634,8190972336055004656,3311188260492353691,1259955522131620796,8075253251348832881,13381393920980383505,16085782508058818997,122637520186864834,2810263764953923739,2163331871886355314,12879664772845083531,3706781436334093234,409827751347552283,1063657664693978910,11183775964003246711,17920359140077058483,8902265762861485357,8893516878269251087,5497809664966806651,7740557442625942395,15865610564525095819,3580638142551276539,16839997614039173040,3310178800336194321,16256597932167262456,12889617260337822129,1256853038685167129,14254701175192736479,2108492917213655670,1006205081921719793,3312056349217964835,14848205773813480237,7821464394037376694,10046560097327570827,8878498718145503084,13168778973093522299,16073925373245204150,11184323614746263106,13524563392122501555,7726122572142423542,3580664881976798315,8214357772803971995,3310446077477263135,3310670390678970173,16075332732700516237,1081173645251031122,2481784319733869316,13310902029351853591,11186397572067225873,17378049755249117617,12760586511496985901,12770842047689069078,12858077425287017651,1636831636444883750,16611078093017377,3312268956105834768,1781369234466058989,144419425115942913,7740406945290460674,12760914488934342935,8083422433498149140,1728588369631302367,3942657893565914990,3312319150154816411,3312599525539110686,8897824766672735213,13164702769880136465,13381076762603957750,1039077192535665465,7740557442086235131,12684308236760869883,16081032853709177523,16171913862519633378,3310902374807171345,3143000110458396542,713439]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w82,w1,w0,w2,w3],[w7,w8,w1,w0,w73,w2,w3],[w7,w8,w35,w1,w0,w2,w3],[w8,w35,w1,w0,w2,w3],[w7,w8,w31,w1,w0,w2,w3],[w8,w31,w1,w0,w2,w3],[w7,w8,w1,w6,w0,w2,w3],[w7,w8,w1,w6,w0,w3],[w22,w7,w8,w1,w0,w3],[w25,w7,w8,w1,w0,w2,w3],[w7,w8,w1,w13,w0,w2],[w26,w7,w8,w1,w0,w2],[w7,w8,w1,w0,w20,w2],[w32,w7,w8,w1,w0,w2],[w8,w1,w6,w0,w21,w2,w3],[w8,w1,w0,w21,w2,w3],[w34,w8,w1,w6,w0,w2,w3],[w8,w1,w50,w0,w2,w3],[w8,w1,w6,w0,w2,w3,w65],[w41,w8,w1,w6,w0,w2,w3],[w41,w8,w1,w0,w2,w3],[w8,w1,w6,w0,w20,w3],[w32,w8,w1,w6,w0,w3],[w8,w156,w1,w6,w0,w3],[w8,w1,w6,w0,w21,w3],[w34,w8,w1,w6,w0,w3],[w47,w8,w1,w6,w0,w3],[w8,w1,w50,w6,w0,w3],[w8,w1,w6,w0,w3,w65],[w84,w8,w1,w6,w0,w3],[w41,w8,w1,w6,w0,w3],[w8,w1,w6,w13,w0,w3],[w26,w8,w1,w6,w0,w3],[w22,w8,w1,w13,w0,w3],[w26,w22,w8,w1,w0,w3],[w8,w1,w93,w0,w2,w3],[w8,w1,w0,w104,w2,w3],[w8,w1,w13,w0,w27,w2,w3],[w8,w1,w0,w27,w2,w3],[w55,w8,w1,w13,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1119 [5417438079641826224,3310146394442632859,13878697329184075833,12819984397375318792,5633426893961742530,3310916358662468275,12935452909492026334,11185582401477739186,3110656031370222395,76686706218828048,18315561035143353055,12859715234132859787,5421053787781530290,3122452456792607547,12876269858988390187,12876560681334219266,8193018251431586617,16121499838749472546,11204443445704651506,7812676022490096351,10055235244022488971,17924013015246365407,7290755155089948205,17500828920107708177,18139292893045647287,16118152142927138605,292166334425017330,13322456095361208251,3714180425858871529,8031376021167864715,17500825404577613552,2165997438259637756,3463597052564577067,5971672993212051504,1237085477868905720,17500899289070755627,17441824070360860,3310431457720205585,5971619119254421406,12879717552148574489,2462063966358253801,1232314650154540843,17488817519160132272,16073659000454848573,1442241565796922115,1259302457480240939,17500726146842992418,3604975059568130995,5971628918861603819,12950579827068165340,1980434972478029301,14042081489680014203,15541957698984553983,12911453115595488945,3669285120012103954,540500086415634979,12951599223210996151,649607973952598964,1957706004786780971,8264871369589831467,3612751332969460401,16069882593628178219,12836018842576796163,13714269976829014834,12738782686134452914,17667048679224291762,11212743961583786769,733513356286493663,16095071184247340535,1671269842813068018,4324545776768825105,13245154636148093730,3708917370789787831,445283667342653623,1886435960399239953,3654515732067311468,13310207672188580763,7821445430749214648,13236616655699959691,2100416818547882168,17992895621829086493,13238533128925937981,1048067163110815672,8929489548936860383,4463666730598915963,7800584145535644209,13309152414737293164,12840742417991849912,16103600481455490999,6272942223247930899,13238533104311056311,17850219122788907191,13175765267206864685,3310683051636504762,16102642318500989947,13310301737275061090,3312275746175104952,13310154690273063750,12759787959438360056,3312066432173209784,10662478842613894031,17922280411148062347,8578777939366082317,10965695217515589855,13924557987306054367,14464176478550190955,10030134895028507638,12914277225984471947,13312099400562899128,278975288316917688,10047836857551997118,10060810630469967755,2584920198992849966,2536208753345113584,3110709907538545547,10465787276253330975,10019396921169969887,9668651755699473260,10050647050782237457,2934925149145527179,4085577463583257227,16108001692919740595,4087212549789496099,7798179778252693278,12912680547716428511,4087214073755251258,12980464339612492511,4088409604242667711,12937489929468087086,13814991022637915705,17549273448628040504,10078825028762449453,4265950341359334115,3581270670024842075,8225545594301282099,4311684215812591915,3100204834355352497,3106975846137320159,8232003895060281122,17856454590842539563,11185704781190264365,12804211696280806367,12877975925394633394,8368777802026061842,2584814676903802658,759421471683353]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w49,w8,w1,w0,w2,w3],[w54,w8,w1,w0,w2,w3],[w8,w1,w0,w129,w2,w3],[w8,w1,w0,w129,w3],[w218,w1,w0,w2,w3],[w8,w1,w46,w0,w2,w3],[w8,w1,w0,w62,w2,w3],[w8,w1,w90,w0,w2,w3],[w8,w1,w85,w0,w2,w3],[w8,w1,w85,w0,w3],[w8,w1,w0,w2,w74,w3],[w33,w8,w1,w0,w2,w3],[w8,w1,w44,w0,w2,w3],[w8,w1,w63,w0,w2,w3],[w4,w9,w1,w66,w0,w2,w3],[w17,w58,w4,w1,w0,w2,w3],[w47,w4,w9,w1,w2,w3],[w4,w9,w1,w51,w2,w3],[w17,w4,w9,w1,w20,w2,w3],[w58,w4,w1,w0,w2,w141,w3],[w4,w9,w1,w6,w141,w3],[w4,w9,w1,w24,w2,w3],[w4,w9,w1,w0,w20,w141,w3],[w4,w9,w1,w0,w2,w562,w3],[w563,w4,w9,w1,w0,w2,w3],[w57,w4,w1,w0,w2,w3,w154],[w57,w58,w4,w1,w0,w2,w3],[w57,w4,w9,w1,w6,w3],[w57,w4,w9,w1,w0,w20,w3],[w57,w4,w1,w0,w2,w3,w11],[w7,w57,w4,w1,w0,w2,w3],[w57,w4,w1,w6,w0,w3],[w22,w57,w4,w1,w0,w3],[w57,w4,w1,w0,w20,w3],[w67,w57,w4,w1,w0,w3],[w564,w4,w1,w0,w2,w3],[w4,w9,w1,w6,w2,w3,w154],[w25,w4,w9,w1,w2,w3,w154],[w4,w9,w1,w0,w20,w2,w154],[w4,w9,w1,w0,w565,w2,w3],[w4,w279,w9,w1,w0,w2,w3],[w58,w4,w9,w1,w6,w2,w3],[w25,w58,w4,w9,w1,w2,w3],[w58,w4,w9,w1,w0,w20,w2],[w32,w58,w4,w9,w1,w0,w2],[w4,w279,w1,w0,w2,w3],[w58,w4,w1,w0,w2,w36,w3],[w14,w58,w4,w1,w0,w2,w3],[w58,w4,w1,w6,w0,w2,w3],[w22,w58,w4,w1,w0,w2,w3],[w26,w58,w4,w1,w0,w2],[w32,w58,w4,w1,w0,w2],[w83,w4,w1,w2,w3],[w4,w9,w1,w18,w2,w3],[w4,w9,w1,w18,w3],[w4,w9,w1,w16,w20,w2,w3],[w67,w4,w9,w1,w16,w2,w3],[w359,w4,w1,w0,w2,w3],[w4,w9,w1,w0,w2,w205,w3],[w14,w4,w1,w0,w280,w2,w3],[w4,w1,w0,w280,w2,w3],[w113,w4,w9,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1069 [2454586798639893307,12714470383608312497,1981287929123566258,3718629843067939627,16245089700523621179,3311044106353843761,16082692030295367627,7710466799098377074,1237982139894904688,3779328426815594770,2175767807525589278,1379001100722943671,11183452727914044254,12912297187833091249,17991884768430647729,9436696232269652541,3403462574903320334,11219097764404769720,8264107176245703137,5926160020082136866,12949172402387365367,17397888053385710356,2382887033206673469,3313368253823259153,13996610652533373895,76608657856050075,3310958450181894695,16071855355923741655,3607707709202697507,13189964817360888499,12913143112374627890,9161412229796945460,3689066805369942499,17441862889864479410,12949735358634881759,17441868192190673849,3582256178922400631,12804773952200250139,3737710286056569530,2489120100660740528,12875935230584820001,13601679132132453874,10070116900200791542,3599255121847038647,13381235864564674039,3598676660108260787,1258626550955433745,17375470868718367515,2895234701457084477,2539449723316316987,2501944292526723504,279074404096746123,7279389876357789886,4918671745222728552,6727608505313477659,16457871692775763483,2685057912488058657,1870458254640135362,8870746252782451909,11991574778647128243,1984815966631693083,18057775491494754955,28740663971697469,7734569000224028343,8589454496722211256,17705650497731540251,10050660434479121213,17812826142309000650,6558843836827206461,411834952661414879,7364409302191539995,13094417841900637024,12915754915974482437,16116870181549744570,9802283047035550771,17295429723441628936,2169462516942345021,5730962097858874971,2322532819337952761,12889392453838596610,16111545592861164981,7711696646910774835,8373281498526608210,16076144573498515323,13207715526500943923,2690239326763101042,5998220418415205970,6683442283961697596,17527433068219618997,14701355708803131984,724616831809629685,12876142519231685968,6172746631638790833,3123296861977256584,2611508632753168864,10755685819280999391,16113322808375000569,1084940368148535107,1090146759406746418,7240459665487148642,12338248756768292342,8878770471223114419,7398071353913029547,10699224194166745014,18177618372244403348,13349758968522568765,4465393659423880709,4927542978404891556,24916060388352438,6438059610977732016,13020944470838100059,17293864513759282355,14684908139744261181,377722218886816294]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w4,w9,w1,w72,w0,w2,w3],[w14,w7,w4,w9,w0,w2,w3],[w14,w4,w9,w1,w6,w2,w3],[w25,w14,w4,w9,w1,w2,w3],[w233,w4,w1,w0,w2,w3],[w4,w9,w1,w6,w2,w3,w11],[w25,w4,w9,w1,w2,w3,w11],[w4,w9,w1,w13,w0,w2,w11],[w4,w9,w1,w0,w20,w2,w11],[w4,w9,w1,w0,w70,w2,w3],[w7,w4,w1,w0,w115,w2,w3],[w4,w1,w0,w115,w2,w3],[w4,w9,w31,w1,w0,w2,w3],[w7,w4,w9,w1,w6,w2,w3],[w25,w7,w4,w9,w1,w2,w3],[w7,w4,w9,w1,w13,w0,w2],[w26,w7,w4,w9,w1,w0,w2],[w7,w4,w9,w1,w0,w20,w2],[w32,w7,w4,w9,w1,w0,w2],[w4,w9,w1,w0,w21,w2,w3],[w4,w9,w0,w21,w2,w3],[w41,w4,w9,w1,w0,w2,w3],[w4,w9,w1,w6,w21,w2,w3],[w4,w9,w1,w21,w2,w3],[w4,w9,w6,w21,w2,w3],[w34,w4,w9,w6,w2,w3],[w4,w9,w1,w6,w2,w3,w65],[w41,w4,w9,w1,w6,w2,w3],[w4,w9,w1,w6,w20,w2,w3],[w32,w4,w9,w1,w6,w2,w3],[w4,w9,w1,w86,w0,w2,w3],[w4,w9,w86,w0,w2,w3],[w4,w9,w1,w0,w2,w110,w3],[w4,w9,w1,w337,w2,w3],[w4,w9,w1,w93,w2,w3],[w25,w4,w9,w1,w20,w2,w3],[w32,w25,w4,w9,w1,w2,w3],[w4,w9,w1,w0,w27,w2,w3],[w4,w9,w0,w27,w2,w3],[w4,w9,w1,w46,w0,w2,w3],[w4,w9,w46,w0,w2,w3],[w4,w9,w1,w0,w2,w148,w3],[w4,w1,w0,w2,w148,w3],[w4,w9,w1,w0,w2,w74,w3],[w317,w4,w1,w0,w2,w3],[w105,w4,w9,w1,w0,w2,w3],[w105,w4,w9,w0,w2,w3],[w4,w9,w1,w121,w2,w3],[w4,w9,w171,w1,w0,w2,w3],[w4,w171,w1,w0,w2,w3],[w4,w9,w1,w44,w0,w2,w3],[w4,w266,w1,w0,w2,w3],[w4,w9,w1,w99,w0,w2,w3],[w4,w9,w1,w119,w2,w3],[w566,w4,w1,w0,w2,w3],[w45,w4,w1,w0,w16,w2,w3],[w4,w10,w0,w16,w2,w3,w11],[w4,w10,w1,w0,w18,w3],[w4,w10,w1,w0,w120,w2,w3],[w4,w1,w24,w16,w2,w3],[w4,w1,w0,w18,w36,w3],[w4,w1,w0,w283,w2,w3],[w4,w1,w0,w16,w2,w172],[w4,w1,w0,w16,w2,w59,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 873 [17599486920379422869,13237852506663506911,8650848307851322407,7307237984633043739,1414410131351382,14716703812990787675,16089311668554912735,6037835180150747731,17956941790004904904,17828469353858741565,601314046034789693,12703312368227080176,5979077769305605,2481740428406122600,992572986869966343,13210147854454861915,17821833458922420152,14303322717556079411,17996481258977722217,13476393996745832884,4746551005524145119,11652981002767894707,10023758800029792870,17527440729192659524,401413815816140394,8902327812921094346,13237341154387983243,13005024597175966561,7225035235460898631,16076596727255004742,12489572089926826114,7357726470451133354,12806187540016511611,11061648942615279799,12855575688306503162,16079964891780472742,7043547127729403457,14675174792578195300,4463660947250684484,15409834363353863619,3737736019028599221,16580876338579530174,16076480363418567092,4883503484079550819,5238170917927881638,9180118467635044260,12998478572734318777,7532863309304345016,18032939931413715878,5421009295047874109,7734464188138734559,16080245578514328171,13020952587235165795,5774189106621998004,13898599449721959816,18050256654660907452,2002842060118246632,1983873311764604004,3083743851127328542,11494985781433476130,18343033690406564786,6081731451711109165,4463805183232726306,12746590801713422325,13255417191949258181,7396637240991507423,6557770702220435972,12155699988978387915,12269311864669874891,4268006054164674148,8530299572497426018,1953187873171724421,7196570831397650523,4466273266988506042,8841598747228990406,5599777447700776875,8596729274887534964,5701373890277356068,13381490866972737716,16952898412230373054,4920544616302666719,4229798173415007199,5464155259704882347,10706337676487713759,6578416875003424772,16068850231273697355,2767706856467341683,1360324513350833700,10416984269309172496,2491096691109331088,16084392722475616409,390523811610829939]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w4,w1,w0,w16,w2,w59],[w28,w7,w4,w0,w16,w2,w3],[w28,w4,w1,w0,w18,w3],[w28,w4,w1,w0,w120,w2,w3],[w4,w37,w1,w16,w2,w3],[w14,w4,w1,w0,w18,w3],[w567,w4,w1,w0,w2,w3],[w4,w30,w1,w0,w18,w2,w3],[w4,w30,w1,w0,w18,w3],[w179,w4,w30,w1,w0,w3],[w4,w1,w61,w16,w2,w3],[w4,w1,w0,w18,w2,w3,w11],[w4,w1,w0,w18,w3,w11],[w179,w4,w1,w0,w3,w11],[w4,w1,w0,w120,w2,w11],[w4,w1,w0,w16,w20,w2,w11],[w4,w1,w0,w16,w70,w2,w3],[w4,w1,w0,w251,w2,w3],[w4,w1,w0,w16,w91,w2,w3],[w39,w4,w1,w0,w18,w2,w3],[w39,w4,w1,w0,w18,w3],[w39,w179,w4,w1,w0,w3],[w4,w35,w1,w16,w2,w3],[w4,w31,w1,w0,w16,w2,w3],[w7,w4,w1,w0,w18,w2,w3],[w7,w4,w1,w0,w18,w3],[w179,w7,w4,w1,w0,w3],[w7,w4,w1,w0,w16,w20,w2],[w95,w1,w0,w18,w2,w3],[w4,w1,w0,w18,w21,w2,w3],[w4,w1,w0,w18,w2,w3,w230],[w88,w4,w1,w0,w18,w2,w3],[w4,w1,w0,w18,w20,w3],[w4,w1,w0,w18,w3,w106],[w32,w4,w1,w0,w18,w3],[w67,w4,w1,w0,w18,w3],[w95,w1,w0,w18,w3],[w4,w1,w0,w18,w21,w3],[w47,w4,w1,w0,w18,w3],[w4,w1,w0,w191,w18,w3],[w4,w1,w0,w18,w3,w230],[w568,w4,w1,w0,w18,w3],[w88,w4,w1,w0,w18,w3],[w569,w4,w1,w0,w2,w3],[w33,w4,w1,w16,w20,w2,w3],[w33,w4,w1,w16,w2,w3],[w192,w4,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1118 [121597580876821984,13154828960213696539,7736817123500441086,12723077826970776939,16937664275323019009,16999756592547854131,16088896358041730553,1115621115939223155,17849810903310120882,17696095543993988925,7526605590562464835,8278941292714999286,3693209754136114143,2641147832247411172,4933487321744041142,9685056193231024706,12682231544382183013,10912948815899209221,13374199591385798635,9131463200537649399,5497088078761146692,2205272515457225292,3310960022997526043,14179088596185427721,9533121915925689421,16117039184399429896,16129428728085572467,17815664319816769139,5382834220304406975,17626132099663938731,8721288806353258301,7730066697079742276,4903849641526961849,2182357634265035587,17371144940031162780,7531523270238742829,9502337652967627094,6557653092788038482,12683613196594322279,7523263568443323571,7531832940404670608,13215450763815247888,17848055176509975430,9292730987961824032,1115653852075933175,13453142052116404626,10860065745776777530,5273136702763407723,17430171073166803935,6558741102761834557,7182040127838306999,526556622853997535,4464273961367711217,1057012868465001847,9502380011833672500,4464273701189443400,4916877528016347080,4465667113016049140,4303677331882060264,4735082302307101364,10649117853831107657,665958766460635632,3692427086665515999,923299198746708907,16357922084386758519,2971803016920300659,16117030516048870903,2804413564465313426,4161177818953969332,9487935877925930923,10583225036757724054,12931853364347092472,5166890776858176314,13575933574023902175,9757178912582483447,4161089926871299960,5280921000382540601,12337463489574037775,16111424892373005227,8599173064999467155,16948583966371687545,16968231798027521707,11042246154201443686,15727660241689744351,12348376647302264970,8915225068929790691,4360574587746777015,5177237381081593726,4509193638629363583,4921260849990183732,5108838948655406663,1057012519590082118,5137045728132350772,12910825272415373641,13005211841334848314,7451179461233598279,10929523221153576892,12939857663480535415,10445136823225789242,8618439952630714617,8428836297782246067,8752598362584858105,11808219933163747116,4966119201907468976,5899565538801544059,4196789239325277692,12950515729364173791,7302699531232326836,6153418554498315810,4463073432108154359,13599879381370518634,9502501249497010911,13576450685921672690,6144127827231094103,17466692625156838758,4463320915716859165,39177]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w4,w1,w0,w570,w2,w3],[w4,w44,w0,w16,w2,w3],[w4,w136,w0,w16,w2,w3],[w4,w1,w0,w326,w2,w3],[w4,w99,w0,w16,w2,w3],[w4,w360,w0,w16,w2,w3],[w4,w1,w0,w149,w2,w3],[w4,w1,w0,w100,w2,w3,w11],[w7,w4,w1,w0,w100,w2,w3],[w4,w1,w0,w100,w2,w3,w327],[w328,w4,w1,w0,w100,w2,w3],[w4,w1,w0,w2,w36,w151],[w14,w4,w1,w0,w2,w151],[w4,w1,w0,w40,w2,w36,w3],[w14,w4,w1,w0,w40,w2,w3],[w4,w1,w0,w40,w2,w11],[w142,w4,w1,w0,w2,w3],[w4,w1,w0,w40,w2,w106],[w32,w4,w1,w0,w40,w2],[w4,w1,w0,w40,w2,w36],[w14,w4,w1,w0,w40,w2],[w4,w1,w0,w40,w2,w252],[w142,w4,w1,w0,w40,w2],[w17,w83,w4,w1,w2,w3],[w19,w47,w4,w1,w2,w3],[w19,w17,w4,w1,w2,w124,w3],[w19,w17,w4,w1,w51,w2,w3],[w19,w4,w1,w51,w2,w3],[w19,w17,w4,w1,w20,w2,w3],[w67,w19,w17,w4,w1,w2,w3],[w19,w7,w4,w0,w2,w36,w3],[w19,w4,w1,w24,w2,w3],[w19,w4,w1,w0,w2,w205,w3],[w14,w359,w4,w1,w0,w2,w3],[w19,w113,w4,w1,w0,w2,w3],[w19,w4,w1,w72,w0,w2,w3],[w19,w14,w4,w0,w2,w3,w11],[w19,w14,w4,w1,w6,w2,w3],[w19,w4,w1,w6,w2,w3,w11],[w19,w4,w1,w0,w20,w2,w11],[w19,w4,w1,w0,w70,w2,w3],[w7,w233,w4,w1,w0,w2,w3],[w19,w4,w31,w1,w0,w2,w3],[w19,w7,w4,w1,w6,w2,w3],[w19,w7,w4,w1,w0,w20,w2],[w32,w19,w7,w4,w1,w0,w2],[w4,w1,w6,w112,w2,w3],[w19,w4,w1,w6,w21,w2,w3],[w19,w4,w1,w21,w2,w3],[w19,w47,w4,w1,w6,w2,w3],[w19,w4,w1,w50,w6,w2,w3],[w19,w4,w1,w6,w2,w3,w65],[w84,w19,w4,w1,w6,w2,w3],[w19,w41,w4,w1,w6,w2,w3],[w19,w4,w1,w6,w20,w2,w3],[w32,w19,w4,w1,w6,w2,w3],[w4,w1,w0,w2,w168,w3],[w19,w4,w1,w0,w2,w74,w3],[w4,w1,w0,w318,w2,w3],[w19,w105,w4,w1,w0,w2,w3],[w19,w4,w1,w121,w2,w3],[w166,w4,w1,w0,w2,w3],[w19,w4,w1,w44,w0,w2,w3],[w19,w4,w44,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1029 [5446175438088518553,2748361433559985131,4943096992404498070,5525821282643550023,4465113268461274186,11554835530483516537,9834042160579731600,18127796964329995161,10833805177073977546,16999714519840351590,2604290821079581860,722177220151995221,6134724176123985947,13520895953648611471,16954867589613597875,2748361439139061739,690570638114843350,413407350506411440,10583323886482828469,12682266126314920060,1600982093987845,7596908327231621385,1231084242345721961,10991316762432147456,2276851706614886400,6756003548135119627,15876751938708430044,585186543755265500,11242591828968145168,11279359800018751573,12961083798437849542,4272591390161882561,7287517256738146432,11345987196922833782,13847285667022722421,17355753329089600269,14228394112654977853,14101860050852840797,1582265250112511245,17294430061064281899,25714544822190104,4465054861879177456,4464716870710974027,8138532683177263195,6757286062714152384,17298224873470276320,17306050180781375600,990892159790329968,6237756026329936863,6582861151809769301,11341925394022653696,17955274177578882831,8139585200531431211,5071581336937981525,7586674984664675295,12345456494315044894,2375565574268017812,4464669061455011652,12805334929512652683,6735148571031760305,17817329871931015391,289836398607244093,16130778909950624735,12991372794648378291,11359168527874175532,8897788218437787515,13422042716007019407,10837555428136643767,4463665657203284310,7833331406701549942,2002695919047949817,6043772733940450219,14645133944525891061,7740772301095136203,16094459565399567222,8555543551916338355,15798062093394692027,13669515357955707871,426502705010146119,16120104887618876383,14114030809727545539,8897964091514022706,16085800078231173922,8911274077174260931,10541999271554036859,2375562924962118523,16097103412860531780,4463547149752908371,16099310911149498204,4464971444374074307,16121896608344550268,4465815869572641987,7754140787928955820,14114118246207204854,4467115491242932156,4272574003235482588,363019018498173771,7306364081730877109,7738985926175189096,16094463806570577394,13597690763628826737,2478710572418445756,13599945694820864246,12277944749198901681,17003638947203457689,5425495486524803917,14291722095452258363,11736184048113537581,15835746984934622423,13779675623661305289,4957383432613856479,16051918868234951799,18213647240554753524,41]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_12 : List (List Nat) := [[w193,w4,w1,w0,w2,w3],[w19,w4,w1,w99,w0,w2,w3],[w19,w4,w99,w0,w2,w3],[w19,w4,w1,w119,w2,w3],[w47,w109,w1,w0,w2,w3],[w109,w1,w51,w0,w2,w3],[w128,w109,w1,w0,w2,w3],[w109,w1,w0,w2,w3,w153],[w290,w109,w1,w0,w2,w3],[w109,w1,w66,w0,w2,w3],[w17,w237,w1,w0,w2,w3],[w17,w109,w1,w0,w20,w2,w3],[w17,w4,w0,w21,w2,w3],[w17,w4,w37,w1,w2,w3],[w47,w4,w1,w0,w124,w3],[w47,w4,w1,w51,w0,w3],[w47,w571,w1,w0,w2,w3],[w47,w4,w0,w21,w2,w3],[w47,w4,w37,w1,w2,w3],[w47,w4,w10,w1,w0,w3],[w28,w47,w4,w1,w0,w3],[w4,w1,w66,w0,w2,w124,w3],[w17,w4,w1,w0,w2,w572,w3],[w17,w4,w86,w0,w2,w3],[w17,w4,w1,w24,w2,w3],[w361,w4,w1,w51,w0,w3],[w4,w1,w51,w0,w2,w3,w153],[w4,w1,w51,w66,w0,w2,w3],[w17,w4,w1,w573,w0,w2,w3],[w574,w1,w51,w0,w2,w3],[w4,w1,w51,w0,w36,w3],[w14,w4,w1,w51,w0,w3],[w4,w30,w1,w51,w0,w2,w3],[w4,w1,w51,w0,w2,w3,w11],[w39,w4,w1,w51,w0,w2,w3],[w7,w4,w1,w51,w0,w2,w3],[w4,w1,w51,w6,w0,w3],[w22,w4,w1,w51,w0,w3],[w17,w4,w0,w27,w2,w3],[w17,w4,w35,w1,w2,w3],[w128,w4,w1,w0,w2,w153],[w4,w1,w575,w0,w2,w3],[w128,w4,w10,w1,w0,w2,w3],[w17,w4,w1,w0,w260,w2,w3],[w17,w4,w46,w0,w2,w3],[w17,w4,w1,w61,w2,w3],[w290,w4,w1,w66,w0,w2],[w4,w10,w1,w66,w0,w2,w3],[w28,w4,w1,w66,w0,w2,w3],[w4,w1,w66,w0,w2,w11],[w576,w4,w1,w0,w2,w3],[w4,w1,w66,w6,w0,w2,w3],[w22,w4,w1,w66,w0,w2,w3],[w26,w4,w1,w66,w0,w2],[w17,w4,w1,w0,w283,w2,w3],[w17,w45,w4,w1,w0,w2,w3],[w17,w7,w4,w10,w0,w2,w3],[w17,w4,w10,w1,w6,w0,w3],[w22,w17,w4,w10,w1,w0,w3],[w17,w4,w1,w0,w2,w172],[w17,w4,w1,w0,w2,w59,w3],[w17,w4,w1,w0,w2,w59],[w17,w4,w1,w13,w0,w2,w11],[w17,w4,w1,w0,w20,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_12 : LevelN true s16_T 6 s16_d_6_12 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1063 [2765775458615905083,6900604685033759270,1954222546059882975,7225374816825626457,17550773291751420340,4412950201691879693,12513848374585904075,9736207740012143339,5073943438877316063,5747847275598879627,13203195600244012105,8698904214991255731,307882716324811743,10037012531135135795,13350651763482350657,7871728928521564850,1943737801237040011,8122013438557827140,813537736051147787,3144792354561214219,17465204937876781867,3477957797294603581,10055317803959891715,10016061970825547275,10042250877505244043,3666067801798792159,3983666826234232880,5424133460200211530,5072332029556978756,1964821662701168174,4463547326000678539,11838686769431921821,14791030137340606276,16468384320630060196,5280264629246548148,4932642583557213044,5152034704619096247,12806781446214927476,16077359956346246257,13382825771767345760,7360089490483342160,12804935043542303922,12974478278705694280,2615010608546070704,4941738231641256994,4463547599836056347,2932323070165099677,17417420330409402306,3132633046649087501,8410316391960307383,13101449616561528606,13194280027983917169,1954072011813794881,4488914409588866548,4789372201040366450,14344098346209133682,2429932908436813906,15813575796516221367,2932748499084972059,7441718343715039810,10054561740626341542,10035223257091879347,4922914103357711597,13070647224632980549,1964787993227314772,15267084689147053707,12949884311421695052,4774426335180534708,6172836559568923204,5984719992166150235,11736229674361319723,4736173516918114926,16457389486939326596,4920327845584353377,15267082772549110555,3109187954530339404,2477225172748818581,11736118031559267625,5013919625061810879,7675339084449659722,10892926255408436646,6833050872220439897,16092085110688627289,13354679520871489970,2307455009733915058,13860769775369957444,18281262342420323162,5059708732291469837,1562990132996977730,9879528209447387153,13044025448545124504,12707762202923980166,5886804702726397445,475379865557867,7315850280779898651,16419938105011117062,0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_13 : List (List Nat) := [[w17,w4,w1,w0,w70,w2,w3],[w17,w4,w1,w0,w91,w2,w3],[w17,w4,w31,w1,w0,w2,w3],[w17,w7,w4,w1,w13,w0,w2],[w17,w7,w4,w1,w0,w20,w2],[w34,w17,w4,w0,w2,w3],[w41,w17,w4,w1,w0,w2,w3],[w17,w4,w155,w0,w2,w3],[w17,w4,w1,w0,w2,w110,w3],[w55,w17,w4,w0,w2,w3],[w17,w4,w177,w0,w2,w3],[w17,w4,w1,w0,w2,w126,w3],[w4,w1,w0,w2,w126,w3],[w577,w4,w1,w0,w2,w3],[w17,w4,w1,w20,w2,w289,w3],[w33,w17,w4,w1,w20,w2,w3],[w33,w17,w4,w1,w2,w3],[w578,w4,w1,w0,w2,w3],[w4,w1,w579,w0,w2,w3],[w17,w4,w362,w0,w2,w3],[w17,w105,w4,w0,w2,w3],[w329,w4,w1,w0,w2,w3],[w580,w4,w1,w0,w2,w3],[w194,w4,w1,w0,w2,w3],[w581,w4,w1,w0,w2,w3],[w38,w43,w1,w0,w2,w3],[w43,w1,w0,w2,w3,w96],[w45,w43,w1,w0,w2,w3],[w43,w10,w1,w6,w0,w3],[w22,w43,w10,w1,w0,w3],[w43,w10,w1,w13,w0,w2,w3],[w43,w10,w1,w0,w2,w3,w60],[w26,w43,w10,w1,w0,w2,w3],[w56,w43,w10,w1,w0,w2,w3],[w4,w1,w0,w114,w2,w3,w96],[w45,w4,w1,w0,w114,w2,w3],[w4,w10,w1,w6,w114,w3],[w26,w4,w10,w1,w114,w2,w3],[w4,w10,w1,w0,w343,w2,w3],[w47,w38,w4,w10,w1,w0,w3],[w22,w38,w4,w10,w1,w0,w3],[w342,w4,w10,w1,w0,w2,w3],[w4,w10,w1,w204,w0,w2,w3],[w38,w14,w4,w1,w0,w2,w3],[w38,w4,w1,w0,w2,w3,w96],[w38,w45,w4,w1,w0,w2,w3],[w38,w4,w10,w1,w6,w0,w3],[w38,w4,w10,w1,w6,w3],[w38,w4,w10,w1,w2,w3,w60],[w26,w38,w4,w10,w1,w2,w3],[w38,w287,w1,w0,w2,w3],[w38,w4,w1,w0,w2,w3,w582],[w38,w4,w1,w204,w0,w2,w3],[w38,w4,w1,w0,w2,w3,w11],[w38,w7,w4,w1,w0,w2,w3],[w38,w4,w1,w6,w2,w3],[w25,w38,w4,w1,w2,w3],[w38,w4,w1,w2,w3,w60],[w26,w38,w4,w1,w2,w3],[w38,w4,w1,w0,w20,w2,w3],[w32,w38,w4,w1,w0,w2,w3],[w4,w37,w10,w1,w0,w2,w3],[w4,w10,w1,w72,w0,w2,w3],[w14,w45,w4,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_13 : LevelN true s16_T 6 s16_d_6_13 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 992 [12970748475737552241,5249071510508189478,7374825746530501703,17316872591447753423,6557248109836230460,17463568283212423904,722192356342054461,15809423597663625728,7641101499783756218,12706092310058434566,2403648383092149,10177559992463287899,13165679632740905061,17777491500883817398,2918939662370217533,11836650846314345531,6164050494538023464,765799198574859866,10022793910288108202,4264414001990961947,2640310302733821108,11044105135446328690,1966829161829087547,4766785742554948123,613087686069803141,1964772467107322624,13334625535834490914,5793327207048066227,16090004643683390754,5423382424021081168,6134564891672163342,12804782986926245154,7350549845346726116,16080135409917960768,4259186155148392163,2640310302733821108,11836738669863535986,10249616473232761823,14619774501360230199,16195774257056055247,16420087124147977715,14042503180364013433,1098302028284428302,17573041550855893983,17294023828979317811,16083390275344404720,247502296685704435,17572868990678629632,8876164904415870454,3708444961083568863,16420069531951767155,8626068802296340349,13399298636492012407,836274734436958128,16419899920586873755,1653911757829046201,17343148792219316959,16104658906183085629,16083849275212106739,17572778512581070563,18392120400262663037,4464007296839520508,3460135643271658750,73799027953594544,16111082643982966619,16095965572128276996,5786551235396391940,12356393825677763551,8636626928304681671,1007305689413826338,6357382464687890265,18148134372741612767,13213647019458819884,17554756168463638713,13538910283505726193,5125192054387301202,75113161346627170,16094472778965601784,12395514269164873360,7434458157291341237,13199062861787422500,14373201093502034557,1008493915137317746,16419948343967350905,412084723491141823,5619081280154230859,11551160885987958928,5616746142706105370,7662874877870364816,13104250681917377976,5619044302664505005,11991403878632565424,13092772776257108151,10439196719698282680,8195038418337642406,10439193494116509484,18283493944478158327,16099011834276698141,5790124370512164752,12518452257347713616,10023758674938669658,7732875930975506655,1705330460982958938,2324998699597242123,13502037362407637606,410533798662537810,67483052]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_14 : List (List Nat) := [[w14,w4,w10,w1,w0,w87,w3],[w14,w4,w37,w10,w1,w0,w3],[w4,w37,w10,w1,w0,w3],[w14,w4,w10,w1,w13,w0,w3],[w56,w14,w4,w10,w1,w0,w3],[w363,w4,w1,w0,w2,w3],[w363,w4,w1,w2,w3],[w4,w10,w1,w6,w0,w3,w96],[w22,w4,w10,w1,w0,w3,w96],[w4,w10,w1,w13,w0,w2,w96],[w4,w10,w1,w286,w0,w2,w3],[w4,w195,w10,w1,w0,w2,w3],[w45,w4,w10,w1,w6,w0,w3],[w22,w45,w4,w10,w1,w0,w3],[w45,w4,w10,w1,w13,w0,w2],[w26,w45,w4,w10,w1,w0,w2],[w4,w195,w1,w0,w2,w3],[w45,w4,w1,w6,w0,w2,w3],[w25,w45,w4,w1,w0,w2,w3],[w26,w45,w4,w1,w0,w2],[w32,w45,w4,w1,w0,w2],[w89,w4,w1,w0,w3],[w7,w4,w10,w0,w36,w3],[w4,w10,w1,w24,w0,w3],[w4,w10,w1,w24,w3],[w4,w10,w1,w13,w0,w36,w3],[w56,w4,w10,w1,w0,w36,w3],[w174,w4,w1,w0,w2,w3],[w4,w10,w1,w6,w0,w3,w11],[w22,w4,w10,w1,w0,w3,w11],[w4,w10,w1,w13,w0,w2,w11],[w4,w10,w1,w61,w0,w2,w3],[w4,w10,w1,w0,w20,w2,w11],[w7,w4,w1,w0,w2,w239,w3],[w4,w1,w0,w2,w239,w3],[w4,w35,w10,w1,w0,w2,w3],[w7,w4,w10,w1,w6,w0,w3],[w22,w7,w4,w10,w1,w0,w3],[w7,w4,w10,w1,w13,w0,w2],[w26,w7,w4,w10,w1,w0,w2],[w7,w4,w10,w1,w0,w20,w2],[w32,w7,w4,w10,w1,w0,w2],[w4,w10,w1,w0,w21,w2,w3],[w4,w10,w0,w21,w2,w3],[w41,w4,w10,w1,w0,w2,w3],[w4,w10,w1,w6,w0,w21,w3],[w4,w10,w1,w0,w21,w3],[w4,w10,w6,w0,w21,w3],[w34,w4,w10,w6,w0,w3],[w4,w10,w1,w6,w0,w3,w65],[w41,w4,w10,w1,w6,w0,w3],[w4,w10,w1,w6,w13,w0,w3],[w26,w4,w10,w1,w6,w0,w3],[w4,w10,w1,w238,w0,w3],[w4,w10,w1,w86,w0,w3],[w22,w4,w10,w1,w13,w0,w3],[w26,w22,w4,w10,w1,w0,w3],[w4,w10,w1,w93,w0,w2,w3],[w4,w10,w93,w0,w2,w3],[w4,w10,w1,w0,w104,w2,w3],[w4,w10,w1,w0,w80,w2,w3],[w4,w1,w13,w0,w80,w2,w3],[w4,w1,w0,w80,w2,w3],[w583,w4,w1,w13,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_14 : LevelN true s16_T 6 s16_d_6_14 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 790 [17272623659590089542,4970842707573612065,5429999080171237446,7396406362104901646,13426040121900492375,1991963616653236129,2162261477501822330,17954850007145140309,5334691285245757,16093114021744729861,195048823240761604,4465086638529145004,836526373511356255,372531298193306591,5616755042850702768,17632635650065096528,6127288215665342493,1104414716645962282,5764974724264196697,13090902768814005095,9608277316656489906,12889068522175878744,1504043970390749880,12229554882485841,5616574633800106075,1504010195814375217,5616076560723212694,4901048586963229057,11623210113284027104,4943849440108695028,8872824690021441147,1504056348465906750,13696818218475057706,13236281313003681712,13380398661565526201,11037895123390216624,16089470004855339899,17304201520535698196,17496851772388376909,4314815650190004813,11711650085636819803,22555520399465062,5616798758612239792,18139297271464835874,17848368814539350797,11172043151774532173,16069728435669770171,18383598890772337008,13281497880241096253,601302019052628747,13020949631507061504,2656842865700635829,2912529671015278261,9507803059710552872,14349840207214526507,3418880819188785010,17325183989111567431,13929053455977046605,351065366504081499,6393713242282290075,200161477187466928,5672204229520882523,12283335400383541874,8628527539783221687,17799799040241248235,1964351381373922273,16463889043977385083,5166945154107133617,8609993481416493342,8626622484893353772,8872790084176848095,16669807902137498807,18076920560860658868,5618137515894997581,13130176878737128370,1079687768130042303,13115854284445204703,5746510640264007167,5744698645092098590,13816802726218190323,12960062282432114873,2471827203146394746,12990177615803086708,17671369116624232881,17434941593174912829,12114109603806834994,5420982986364564703,11181862504649149243,5617825491603240159,10439160377901375394,29337128590910069]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_15 : List (List Nat) := [[w4,w10,w1,w0,w27,w2,w3],[w4,w10,w13,w0,w27,w2,w3],[w4,w10,w0,w27,w2,w3],[w55,w4,w10,w13,w0,w2,w3],[w173,w4,w10,w1,w0,w2,w3],[w173,w4,w1,w0,w2,w3],[w54,w4,w10,w1,w0,w2,w3],[w54,w4,w10,w0,w2,w3],[w4,w10,w1,w0,w129,w3],[w4,w10,w116,w1,w0,w2,w3],[w4,w116,w1,w0,w2,w3],[w4,w10,w1,w46,w0,w2,w3],[w4,w10,w1,w94,w0,w2,w3],[w4,w1,w94,w0,w2,w3],[w4,w10,w1,w90,w0,w2,w3],[w4,w10,w1,w85,w0,w3],[w4,w10,w1,w0,w2,w74,w3],[w4,w10,w0,w2,w74,w3],[w33,w4,w10,w1,w0,w2,w3],[w4,w10,w1,w44,w0,w2,w3],[w4,w10,w44,w0,w2,w3],[w4,w10,w1,w63,w0,w2,w3],[w584,w4,w1,w0,w2,w3],[w4,w30,w1,w24,w0,w2,w3],[w4,w30,w1,w24,w2,w3],[w180,w4,w30,w1,w2,w3],[w4,w1,w24,w0,w2,w3,w11],[w4,w1,w24,w2,w3,w11],[w180,w4,w1,w2,w3,w11],[w4,w1,w13,w0,w2,w36,w11],[w4,w1,w0,w70,w36,w3],[w4,w1,w0,w2,w205,w11],[w4,w1,w0,w2,w585,w3],[w39,w4,w1,w24,w0,w2,w3],[w39,w4,w1,w24,w2,w3],[w39,w180,w4,w1,w2,w3],[w4,w31,w1,w0,w36,w3],[w7,w4,w1,w24,w0,w2,w3],[w7,w4,w1,w24,w2,w3],[w180,w7,w4,w1,w2,w3],[w7,w4,w1,w13,w0,w2,w36],[w4,w1,w24,w0,w21,w2,w3],[w4,w1,w24,w0,w2,w3,w364],[w196,w4,w1,w24,w0,w2,w3],[w4,w1,w24,w13,w2,w3],[w4,w1,w24,w2,w3,w60],[w26,w4,w1,w24,w2,w3],[w56,w4,w1,w24,w2,w3],[w4,w1,w24,w21,w2,w3],[w47,w4,w1,w24,w2,w3],[w4,w1,w122,w24,w2,w3],[w4,w1,w24,w2,w3,w364],[w586,w4,w1,w24,w2,w3],[w196,w4,w1,w24,w2,w3],[w197,w4,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_15 : LevelN true s16_T 6 s16_d_6_15 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1150 [12710088315980688365,17572900633381257653,17885165706517401307,12295757146789745485,5619125501701659419,6150070873290515186,1139197341642940507,13489652036378096575,6297791935795307443,13487716902291502472,1379345058284551951,5620227648757006815,16086280780592671683,5075292670394306355,8270705921587263620,8595265464193935211,13284228087240585764,12949172453814254481,16136678398130647284,2834564240146234802,2657002497676567874,12805334733412322812,7327606517610635073,16085718010157981506,1463094506633277508,7089268680838799179,1070546665865676384,3758488843804119263,7234583154580222775,3166608821639923030,4810661496933253831,4962826443291978612,8461045177713107107,8233824057372906271,11487406609395036663,13509593001936569458,5618416750370820255,9378811418569830929,12682226870920783466,11143758263084048533,12734403724474686075,10719914644398380985,8904822774882089385,1975220521106126025,5519526710198614707,12130921361011132706,4947595951633391496,17972576678412869565,11189669060758735648,4947631135948837956,11839387738354304223,4735049696548110914,12336546305921169076,7718687369572600499,5617421533353092793,5095458257368309684,17614789755407705892,7722345719629390925,2920959671964799275,5421009294772405330,2893679764087252992,840411345132726402,12232988226549947291,11067234042482438697,11041342716177508676,5300990446146073129,2442327921554415508,17583546031662190066,6756819577717658957,4926662349708115274,5618339580844129780,4661423589155715365,12979976977411006276,5268635959285861883,13492208481137834820,6115768329917299636,12984943453584079764,5281510856854814954,13349873814265904052,1503949728664907931,16085772985819258716,14637935347245299345,10556651461735391933,831891725846467084,17616756328713882523,2688075328271405389,1955312692051453994,12734403720162939082,10550685729247500697,11578959213872855714,12057507956075585354,16076621564604654117,5902401737068226644,12990545961904289194,9880328725879376279,928108694636942559,12973538575994125704,11883851093935962544,18353378719907623652,4662514878186186301,1966459231933828763,5238166068463915999,11172176859090930244,5617250195329489675,12269298488543484913,7753415812108628522,5280920929262308203,11714543875837958810,5377492268235858106,2208827461591520479,10059256325182562850,13380398635429759771,13988402096014602425,13892290795414616736,868238814592781808,13153136843036511035,10511227972032497249,18105841722344164860,10048845]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_16 : List (List Nat) := [[w4,w1,w0,w2,w587,w3],[w4,w46,w0,w2,w36,w3],[w4,w177,w0,w2,w36,w3],[w4,w1,w0,w62,w36,w3],[w4,w1,w0,w2,w588,w3],[w4,w1,w222,w0,w2,w3],[w589,w4,w1,w0,w2,w3],[w4,w1,w152,w0,w2,w3,w11],[w7,w4,w1,w152,w0,w2,w3],[w4,w1,w152,w0,w2,w3,w590],[w591,w4,w1,w152,w0,w2,w3],[w4,w1,w0,w2,w59,w11],[w118,w4,w1,w0,w2,w3],[w4,w1,w0,w2,w59,w60],[w26,w4,w1,w0,w2,w59],[w4,w1,w0,w2,w59,w267],[w118,w4,w1,w0,w2,w59],[w14,w89,w4,w1,w0,w3],[w28,w14,w4,w1,w0,w87,w3],[w28,w14,w4,w37,w1,w0,w3],[w28,w4,w37,w1,w0,w3],[w28,w14,w4,w1,w13,w0,w3],[w28,w56,w14,w4,w1,w0,w3],[w28,w4,w1,w6,w0,w3,w11],[w28,w4,w1,w13,w0,w2,w11],[w7,w174,w4,w1,w0,w2,w3],[w28,w7,w4,w1,w6,w0,w3],[w28,w7,w4,w1,w13,w0,w2],[w26,w28,w7,w4,w1,w0,w2],[w4,w1,w6,w223,w0,w3],[w28,w4,w1,w6,w0,w21,w3],[w28,w4,w1,w0,w21,w3],[w28,w4,w1,w6,w0,w3,w65],[w28,w41,w4,w1,w6,w0,w3],[w4,w1,w0,w143,w2,w3],[w28,w4,w1,w0,w27,w2,w3],[w4,w1,w0,w2,w319,w3],[w28,w54,w4,w1,w0,w2,w3],[w28,w4,w1,w0,w129,w3],[w213,w4,w1,w0,w2,w3],[w28,w4,w1,w46,w0,w2,w3],[w28,w4,w46,w0,w2,w3],[w220,w4,w1,w0,w2,w3],[w28,w4,w1,w90,w0,w2,w3],[w28,w4,w1,w85,w0,w3],[w47,w75,w1,w0,w2,w3],[w14,w75,w1,w0,w87,w2,w3],[w14,w75,w37,w1,w0,w2,w3],[w75,w37,w1,w0,w2,w3],[w113,w75,w1,w0,w2,w3],[w75,w1,w0,w2,w3,w130],[w207,w75,w1,w0,w2,w3],[w75,w1,w72,w0,w2,w3],[w14,w75,w1,w13,w0,w2,w3],[w56,w14,w75,w1,w0,w2,w3],[w14,w4,w0,w21,w2,w3],[w47,w4,w1,w87,w2,w3],[w113,w4,w1,w0,w87,w2,w3],[w4,w1,w0,w87,w2,w3,w130],[w207,w4,w1,w0,w87,w2,w3],[w4,w1,w72,w0,w87,w2,w3],[w14,w4,w1,w0,w349,w2,w3],[w14,w4,w93,w0,w2,w3],[w365,w4,w37,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_16 : LevelN true s16_T 6 s16_d_6_16 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1066 [13351830714575448985,11067075092455647638,4907546198501631526,7299759558535693428,409927621791718212,11129887788643190528,8102144071345735680,10500609088673192311,13020954611167238536,6239061394521298099,2157899469868865174,14173871136333684697,868088954197663936,11047933939370333730,4936987228213291835,1957819430480282968,10198023492211136811,14963449905723848922,1562749781607613700,16502691725015989761,7748558546252445361,13406735789774415538,7649401923065873331,17487955363912163926,17679533147957114685,12707757027756813148,7721058010907598598,475975568595794,1955155240147703007,9811966085092472091,6558004886022250342,17323957794271458736,13066379947573765453,12746790789784431398,1969482333318742017,1957722363363269410,1953250184648711979,2163329100945904053,10670802077574100002,4640078707696884628,13041091972656586523,4769241301126197985,7268688087659896606,11172113795351895874,16092316804377054491,2158781134276339236,10163387902082735946,5697938495818534683,6218902152644283898,2159141168253502904,12804641635336249226,7268558139928196711,11172160698720855591,5671174236654384155,4734097216144927638,1979065903450573086,18132018883812261407,1953237581432587853,5616944069656399952,13137603874232232006,16136959120797016609,15716988413220855251,7731338379617069964,2745818507183677547,12906668377323498278,11664081166999543693,7753340895644838718,4261043568165435528,612554674365418267,2429236468328715877,7753258038622625266,10000294726423897311,1965170930661414111,17417821209552923662,1953285821705262669,2765780131540323131,2158661429786665510,12804209557666848571,4781427957255756602,6227300464819486915,14289346237509733388,1221827093742232132,12330371394558739572,13813740221616046095,3183071941602030275,3477905571105013023,16595201469899398915,3694149562835663684,5148373832872977631,13093005091459285271,526341370361955011,8377833304404475843,4716640121026200619,3187188626976013383,3226281556370742075,16088164058901033004,8593994747806432612,3480548997082701633,4957746600550298847,8594157216129492132,5138032967299638340,8421514363922760820,5330141335723134453,10851227531621348998,17691440417927960165,4951182654310807373,4774453628650341478,8377899607055982404,7041402434527]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_17 : List (List Nat) := [[w113,w4,w37,w1,w0,w2,w3],[w4,w37,w1,w0,w2,w3,w130],[w207,w4,w37,w1,w0,w2,w3],[w4,w37,w1,w72,w0,w2,w3],[w14,w4,w346,w1,w0,w2,w3],[w14,w241,w4,w1,w0,w2,w3],[w4,w37,w1,w86,w0,w2,w3],[w4,w37,w1,w0,w2,w3,w592],[w241,w4,w37,w1,w0,w2,w3],[w4,w37,w30,w1,w0,w2,w3],[w4,w37,w1,w0,w2,w3,w11],[w39,w4,w37,w1,w0,w2,w3],[w7,w4,w37,w1,w0,w2,w3],[w4,w37,w1,w6,w2,w3],[w25,w4,w37,w1,w2,w3],[w4,w37,w1,w0,w20,w2,w3],[w32,w4,w37,w1,w0,w2,w3],[w14,w4,w0,w2,w74,w3],[w14,w4,w224,w1,w0,w2,w3],[w14,w4,w31,w1,w0,w3],[w113,w4,w1,w0,w2,w130],[w4,w224,w1,w0,w2,w3],[w14,w4,w1,w288,w0,w2,w3],[w14,w4,w44,w0,w2,w3],[w14,w4,w1,w347,w0,w2,w3],[w14,w4,w1,w0,w70,w3],[w207,w4,w1,w72,w0,w2],[w4,w1,w72,w0,w2,w11],[w593,w4,w1,w0,w2,w3],[w4,w1,w72,w6,w0,w2,w3],[w25,w4,w1,w72,w0,w2,w3],[w32,w4,w1,w72,w0,w2],[w14,w4,w1,w13,w0,w2,w11],[w14,w4,w1,w61,w0,w2,w3],[w14,w4,w1,w0,w20,w2,w11],[w14,w4,w1,w135,w0,w2,w3],[w14,w4,w35,w1,w0,w2,w3],[w14,w7,w4,w1,w13,w0,w2],[w14,w7,w4,w1,w0,w20,w2],[w34,w14,w4,w0,w2,w3],[w41,w14,w4,w1,w0,w2,w3],[w14,w4,w184,w0,w2,w3],[w14,w4,w1,w0,w104,w2,w3],[w14,w4,w1,w0,w97,w2,w3],[w4,w1,w13,w0,w97,w2,w3],[w4,w1,w0,w97,w2,w3],[w366,w4,w1,w13,w0,w2,w3],[w366,w4,w1,w0,w2,w3],[w14,w4,w13,w0,w27,w2,w3],[w14,w4,w0,w27,w2,w3],[w55,w14,w4,w13,w0,w2,w3],[w55,w14,w4,w0,w2,w3],[w594,w4,w1,w0,w2,w3],[w4,w1,w330,w0,w2,w3],[w14,w4,w221,w0,w2,w3],[w14,w54,w4,w0,w2,w3],[w259,w4,w1,w0,w2,w3],[w595,w4,w1,w0,w2,w3],[w14,w4,w1,w0,w62,w3],[w14,w111,w4,w1,w0,w2,w3],[w111,w4,w1,w0,w2,w3],[w596,w4,w1,w0,w2,w3],[w181,w14,w4,w0,w2,w3],[w33,w14,w4,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_17 : LevelN true s16_T 6 s16_d_6_17 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 833 [10048902509511909259,17921452790930765023,7536166281304924113,164941471058471257,8421703050665035205,13813741147580604252,15130571552213981345,5620057886813607051,17922538480807189463,9635255628391629521,7545991950633580727,8406613459145635494,8587373435384461851,17903399190204903910,5427441682233227085,16081019617991414853,2687331892705267556,4933504575212483652,4649086544028903234,8871515893657745268,8532726333169146667,526342080898029157,4901225315379333620,4911725940314414964,16073982894699481159,3275488356351758708,2605178747149780152,8594121567946485319,9418200120768402100,12876834171239617880,3050489768379654372,11070606215201842546,9574532698481205685,8454791716928117073,9574496613219612459,16475516887474573394,2322782025851191057,17487662138251080705,5618890433662597251,16078510969145394488,1600889507808450,16097466061539442858,13097276827879363716,4229484437905475333,17763568525275319797,5618436107556693837,17781019793022466936,5616697779220219981,3560242849128147000,4878440794857649311,15525111367115236996,2712553993560675678,8948076613440848466,6444896542440129759,12249797239922367237,12974390330684101888,5010350562504623027,17632635650091272052,5074036319327128621,648524601298847328,2766936566336585830,2613364159141852227,13347426636023390018,6225525169213640932,14610485990815760928,4269663909492366238,4924234792916304955,9802234168340280439,9574487430191870663,13020959875792326138,5793329405038322612,3313388046776137096,7268774949152939964,4918972803934012338,308342941487155814,9633293061529272871,7057904801176978655,214097786]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_18 : List (List Nat) := [[w14,w4,w136,w0,w2,w3],[w14,w4,w1,w63,w0,w2,w3],[w22,w4,w30,w1,w367,w2,w3],[w4,w30,w1,w0,w597,w2,w3],[w4,w30,w1,w242,w0,w2,w3],[w71,w7,w4,w1,w0,w2],[w71,w4,w30,w1,w2,w48,w3],[w22,w71,w4,w30,w1,w2,w3],[w71,w598,w1,w0,w2,w3],[w599,w4,w1,w0,w2,w3],[w4,w1,w242,w0,w2,w3],[w71,w4,w1,w0,w2,w11],[w71,w4,w1,w2,w48,w3],[w22,w71,w4,w1,w2,w3],[w4,w30,w1,w600,w0,w2,w3],[w4,w175,w30,w1,w0,w2,w3],[w138,w7,w4,w1,w0,w2],[w138,w4,w1,w0,w601,w2,w3],[w138,w4,w175,w1,w0,w2,w3],[w4,w175,w1,w0,w2,w3],[w138,w4,w1,w0,w2,w11],[w7,w4,w30,w1,w6,w0,w2],[w7,w4,w30,w1,w0,w2,w48],[w22,w7,w4,w30,w1,w0,w2],[w25,w7,w4,w30,w1,w0,w2],[w92,w4,w1,w0,w2],[w4,w30,w1,w6,w0,w2,w11],[w4,w30,w1,w0,w2,w48,w11],[w22,w4,w30,w1,w0,w2,w11],[w25,w4,w30,w1,w0,w2,w11],[w4,w1,w6,w0,w169,w2,w3],[w4,w1,w0,w169,w2,w3],[w602,w4,w1,w6,w0,w2,w3],[w4,w30,w6,w0,w21,w2,w3],[w4,w30,w0,w21,w2,w3],[w34,w4,w30,w6,w0,w2,w3],[w603,w4,w1,w0,w2,w3],[w206,w4,w30,w0,w2,w3],[w4,w1,w604,w0,w2,w3],[w4,w1,w605,w0,w2,w3],[w4,w1,w50,w6,w0,w2,w11],[w4,w1,w50,w0,w2,w11],[w4,w1,w606,w0,w2,w3],[w127,w4,w1,w6,w0,w2,w3],[w127,w4,w1,w0,w2,w3],[w4,w1,w6,w13,w0,w2,w11],[w4,w1,w6,w61,w2,w3],[w4,w1,w6,w0,w20,w2,w11],[w4,w1,w6,w0,w70,w3],[w4,w1,w0,w2,w225,w11],[w4,w1,w0,w2,w253,w3],[w4,w86,w0,w2,w3,w11],[w4,w155,w0,w2,w3,w11],[w4,w1,w0,w2,w110,w11],[w4,w1,w0,w2,w269,w3],[w22,w4,w1,w13,w0,w2,w11],[w22,w4,w1,w0,w70,w3],[w4,w1,w0,w104,w2,w11],[w4,w1,w0,w254,w2,w3],[w25,w4,w1,w61,w2,w3],[w25,w4,w1,w0,w20,w2,w11],[w4,w1,w13,w0,w27,w2,w11],[w55,w4,w1,w13,w0,w2,w11],[w4,w1,w13,w0,w2,w101,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_18 : LevelN true s16_T 6 s16_d_6_18 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1006 [32810384867984816,16091536359699099784,11715406000266301060,5618124164365093241,10761492120469014008,6557246900039288031,17678345209828925184,1823394582735358285,3130196054973395035,13410345338087156531,9490133410361094834,13211456268784936010,12882449537231915896,537255789309148019,16080469670268876294,6225569343945006980,17966415826632014458,25620476363090253,1988701309608714069,6435077409025521435,670459740270108187,1990602761990460842,17417874684224137813,10727323604611750957,10739301319372787188,10989091532063091042,6557246899384390879,5421009295299471104,11538794754678239711,5616480994993727066,16111769605496954745,409927621809624980,17367574053068051792,18426012787346311501,16109912558002575693,11138773629114751124,16149363378699867359,16811371799895428597,1209583708240057567,6413646273271010527,6478795251814234884,6715112292108702943,18357480545325890457,7089397299169266253,9611287242676711647,11660628105030924632,3048373735239808778,13378085531980110250,6369923535111174663,14180029168500233574,4909599021674806932,2903779745748171673,2473996108765063464,13351830714578090389,6225415691760153012,15194893471998911015,5354201354600409990,2029783324587900303,8198026139316585771,362741303748541323,2028417007834606245,5420957681931768543,7072382467269737291,13969977636228202949,16076756021282731712,15194894910671144356,17742579399407929432,13310902029351881573,9404108943492801608,6184251125924371362,3977460390008512392,2507165737150268531,14945044216691582647,5787889342763938495,13970002569737955461,4281581203293146612,7734464291978033995,2893677556713364587,12181666806863521926,8812969573592879844,12682217099105842345,17358755672738168837,9688259373009485,13164323761672339935,5920134158732297554,4281633690150362987,5929951305224895339,13377062441342167890,5617993224622081670,17988748576240754554,8378585069515681069,3638781084290168503,13385225197278933867,372458652254990610,16102406422958344277,1966730856576056001,3034048909205198363,1953229746609882738,1953159243219568810,13969927113870418534,16097758761989534204,1078720216784321]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_19 : List (List Nat) := [[w49,w4,w1,w13,w0,w2,w11],[w49,w4,w1,w0,w2,w11],[w187,w4,w1,w13,w0,w2],[w4,w1,w61,w0,w27,w2,w3],[w607,w4,w1,w0,w2,w3],[w33,w4,w1,w0,w2,w11],[w320,w4,w1,w0,w20,w2],[w608,w1,w0,w70,w2,w3],[w321,w4,w1,w0,w2,w3],[w7,w4,w1,w135,w0,w2],[w4,w1,w273,w0,w2,w3],[w352,w4,w1,w0,w2,w3],[w7,w4,w1,w0,w91,w2],[w199,w4,w1,w0,w2,w3],[w4,w1,w0,w91,w48,w3],[w25,w4,w1,w0,w91,w3],[w7,w92,w4,w1,w0,w2],[w39,w7,w4,w1,w0,w73,w2],[w39,w7,w4,w35,w1,w0,w2],[w39,w7,w4,w1,w0,w2,w98],[w39,w7,w4,w31,w1,w0,w2],[w39,w7,w4,w1,w6,w0,w2],[w39,w7,w4,w1,w0,w2,w48],[w39,w22,w7,w4,w1,w0,w2],[w39,w25,w7,w4,w1,w0,w2],[w4,w1,w6,w176,w0,w2,w3],[w4,w1,w176,w0,w2,w3],[w4,w1,w0,w2,w270,w3],[w226,w4,w1,w0,w2,w3],[w39,w4,w86,w0,w2,w3],[w271,w4,w1,w0,w2,w3],[w77,w35,w1,w0,w2,w3],[w77,w31,w1,w0,w2,w3],[w7,w77,w1,w6,w0,w2,w3],[w7,w77,w1,w0,w2,w48,w3],[w22,w7,w77,w1,w0,w2,w3],[w25,w7,w77,w1,w0,w2,w3],[w26,w7,w77,w1,w0,w2],[w32,w7,w77,w1,w0,w2],[w4,w1,w0,w73,w2,w98,w3],[w4,w31,w1,w0,w73,w2,w3],[w7,w4,w1,w6,w73,w2,w3],[w7,w4,w1,w0,w217,w2,w3],[w32,w7,w4,w1,w0,w73,w2],[w4,w35,w31,w1,w0,w2,w3],[w7,w4,w368,w1,w0,w2,w3],[w7,w369,w4,w1,w0,w2,w3],[w26,w7,w4,w35,w1,w0,w2],[w7,w4,w35,w1,w6,w2,w3],[w25,w7,w4,w35,w1,w2,w3],[w32,w7,w4,w35,w1,w0,w2],[w4,w35,w1,w46,w0,w2,w3],[w4,w368,w1,w0,w2,w3],[w369,w4,w1,w0,w2,w3],[w4,w35,w1,w6,w2,w3],[w25,w4,w35,w1,w2,w3],[w7,w4,w1,w6,w0,w98,w3],[w7,w4,w1,w353,w0,w2,w3],[w26,w7,w4,w1,w0,w2,w98],[w7,w147,w31,w1,w0,w2,w3],[w137,w7,w4,w1,w0,w2,w3],[w32,w7,w4,w31,w1,w0,w2],[w7,w4,w31,w1,w6,w0,w3],[w22,w7,w4,w31,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_19 : LevelN true s16_T 6 s16_d_6_19 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 983 [2158301559706878229,15262769287630176236,15265695165588567379,3310704406712321635,945184750057681373,5421072143013212383,9703716130040200011,1255127134762092392,13166420091063699121,4463602360012054006,9377029565582663464,9613802779774415400,512870158316003192,1636837134003040363,4772473792347388766,15122850614799280676,5618381374247516339,11880471962715480010,5618381295466909967,4272574141585219339,5011252861174516555,11580125853689297477,13021230036857411498,8541193964814886403,11652183590562395948,17560906224109125658,1153450394209176397,17777078868783400273,5450402871338040141,7677124582757874190,13309493555174213798,9502467172139397560,12296714704249420707,30122705338310135,13221064051383795819,12144086924059510454,10037947244219647880,17692392591607757434,13496713774395398989,11880374767943634421,11190865635744997277,12343799938747901151,13496724741894589944,5616273186175104223,17367486408889858251,10727428125902817613,4616430745982553597,18424259700327363807,17921195079062059853,14326477875538566701,1021745045964108726,16696062450263581407,9824077443170943425,9015638628712910325,12949172425927717087,7771891303980619348,5421041501879167080,9685173974235167563,7780856735134066818,17777607370561807071,3074160366694689613,12949354807419311170,2483847917628273844,16262568335918925930,1418981308129072592,372439239870297375,4976854768169603089,8337660191143906804,3130766224449057083,5964137218561869102,13066003407939375445,12737551074848989018,16092305611127467888,7804163200922617284,14186070181666796811,12344739846948194035,1230242122865331699,1248374613442762000,5616271390166660927,13231313268517196188,6249956122323561266,3843086045632316639,5619285530422146731,14186239130016135164,4230371962288623098,16347922357385583093,2111616536333013069,11801607381276866623,6363733193445790943,15339076101274886683,6152133555383521971,16520872689193508635,5618348033332563441,5082922975222882141,10049984102222478164,13080801508049062048,11918308315613148339,15122993502557136474,10055410066317162684,17629985203955049830,4733764045962441293,13246458544786856612,5617484868702593457,17657377551044516780,3135917851322328665,17398524478141027551,11457915200947842605,16108065255195366071,16117624381530567364,6135921497281485780,6077378093788415199,500528814243503902]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_20 : List (List Nat) := [[w26,w7,w4,w31,w1,w0,w2],[w147,w31,w1,w0,w2,w3],[w4,w31,w1,w44,w0,w2,w3],[w4,w31,w1,w0,w609,w2,w3],[w137,w4,w31,w1,w0,w2,w3],[w137,w4,w1,w0,w2,w3],[w4,w31,w1,w6,w0,w3],[w22,w4,w31,w1,w0,w3],[w7,w4,w1,w0,w64,w2,w3],[w4,w1,w6,w0,w64,w2,w3],[w4,w1,w0,w64,w2,w3],[w331,w4,w1,w6,w0,w2,w3],[w7,w4,w6,w0,w21,w2,w3],[w7,w4,w0,w21,w2,w3],[w34,w7,w4,w6,w0,w2,w3],[w34,w7,w4,w0,w2,w3],[w7,w4,w1,w50,w6,w0,w2],[w84,w7,w4,w1,w6,w0,w2],[w7,w4,w1,w6,w13,w0,w2],[w26,w7,w4,w1,w6,w0,w2],[w7,w4,w1,w6,w0,w20,w2],[w32,w7,w4,w1,w6,w0,w2],[w7,w4,w123,w1,w0,w2,w3],[w4,w123,w1,w0,w2,w3],[w7,w4,w370,w0,w2,w3],[w206,w7,w4,w0,w2,w3],[w7,w103,w4,w1,w0,w2,w3],[w103,w4,w1,w0,w2,w3],[w22,w7,w4,w1,w13,w0,w2],[w26,w22,w7,w4,w1,w0,w2],[w7,w144,w4,w1,w0,w2,w3],[w144,w4,w1,w0,w2,w3],[w25,w7,w4,w1,w0,w20,w2],[w32,w25,w7,w4,w1,w0,w2],[w49,w7,w4,w1,w0,w2],[w7,w274,w4,w1,w0,w2],[w7,w4,w1,w0,w62,w2],[w33,w7,w4,w1,w0,w2],[w7,w275,w4,w1,w0,w2],[w7,w4,w1,w63,w0,w2],[w276,w4,w1,w6,w0,w2,w3],[w4,w156,w1,w0,w21,w2,w3],[w4,w156,w0,w21,w2,w3],[w4,w156,w1,w0,w2,w3,w65],[w41,w4,w156,w1,w0,w2,w3],[w234,w1,w6,w0,w21,w2,w3],[w34,w4,w1,w0,w21,w2,w3],[w4,w1,w50,w0,w21,w2,w3],[w41,w4,w1,w0,w21,w2,w3],[w4,w1,w6,w24,w21,w2,w3],[w4,w1,w6,w0,w18,w21,w3],[w4,w1,w6,w0,w333,w2,w3],[w234,w1,w0,w21,w2,w3],[w4,w1,w13,w0,w21,w2,w3],[w4,w1,w0,w21,w20,w2,w3],[w34,w4,w1,w6,w0,w2,w134],[w4,w1,w6,w0,w2,w134],[w34,w4,w1,w6,w0,w53,w2],[w4,w1,w6,w0,w53,w2,w3],[w4,w1,w6,w0,w53,w2],[w34,w47,w4,w1,w0,w2,w3],[w34,w47,w4,w0,w2,w3],[w34,w4,w1,w50,w0,w2,w3],[w34,w4,w1,w0,w2,w3,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_20 : LevelN true s16_T 6 s16_d_6_20 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1016 [8358352016401889323,17819383817212654529,518459826253813037,12731723614509724471,3102502918658776832,6071563868399935275,8267401078290217651,4285079112329968470,12259996907780236474,13312308305639855717,8302168660961110193,8392008576433005255,6608992037378449223,6158465912399784885,2158038818749304307,5642436809534529533,6121200606018585823,16096470273371792607,12950070900192833956,640882303281968052,16492074418133411848,5618334810984817258,12384421773882382446,8743161292847995379,17171645314536811172,9549964667046544457,5616537251049927748,10517276513224489470,8197838802140824644,16086662121317694122,12684537909653472500,17295423460040376325,16109180119488098125,16093020490348493300,16105985935019997426,14937874882645326580,7948289245060222453,16491987556773080569,5616539451861628505,16093860641158169967,11237289648051846900,17500748244986623199,5618338343884377586,2728704177363441839,18396634882996695775,16085597279161271519,1179367730108936197,13527441493599575883,6225472380226332806,2478675999425739580,16984138556429939424,4929304604076917696,13527568781202966660,6769644409783848441,17561083157045108528,12949262759149387869,2473996108764973091,13527606042073898485,423180438953768630,17754749178244783608,17730100369261842221,7439688750516012511,8957091236551717599,7307237984633043800,17717687971217549142,6769514444362596445,1248994348249351632,7934767858866030592,16122690895990677291,1429012553066383621,17410305791232608542,5618390914282159917,15339134221957783453,17429476319175777790,17243708313288380477,16073649115145831903,16531400695875633173,17488044560077430257,16118187296982825021,2005473305369808133,4463512901577054337,2111617070903791920,17786086076628456671,9223724146613136925,6367533382230734168,13232984273561075194,11652978367857908488,6771912505707432871,11607429525722750769,10742738128460691323,6043628173625340895,16110612408374964348,8910292378761885205,8404020228877941707,12111832450884101343,17421477592945676743,16078200257470516765,13682462455803988004,10542357499304868272,8841636385675671243,2783609363215236596,4743545592642540511,16089978144677380564,810846481869064275,18179114423153852592,5905590520645557748,278960081568717860,1576186352437785718,1043546028632355927,6769045682233910495,73958588967254977,14390430034714032049,13961695101731324358,9807782090957567665,15640428345652469532,12810409657757539868,15086478738891601847,6162506857175808891,17810159763728504287,13092064172959538973,6771081860756815351,8872757502880378898,16122409432590520094,17520655567260966677,7563531077039374941,4761957794590303711,12085610835140272020,1576050266492526071,12081644917882969596,18016458760389141983,6483078866590515021,10058260083167]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_21 : List (List Nat) := [[w84,w34,w4,w1,w0,w2,w3],[w34,w41,w4,w1,w0,w2,w3],[w4,w1,w0,w53,w2],[w34,w4,w1,w13,w0,w2,w3],[w26,w34,w4,w1,w0,w2,w3],[w34,w4,w1,w0,w20,w2,w3],[w32,w34,w4,w1,w0,w2,w3],[w4,w1,w277,w6,w0,w2,w3],[w41,w47,w4,w1,w0,w2,w3],[w4,w1,w6,w0,w200,w2,w3],[w610,w4,w1,w6,w0,w2,w3],[w33,w4,w1,w6,w2,w3],[w49,w4,w1,w6,w0,w3],[w4,w1,w50,w0,w2,w65],[w4,w1,w0,w200,w2,w3],[w4,w611,w1,w6,w0,w2,w3],[w190,w4,w1,w6,w0,w2,w3],[w4,w1,w102,w6,w0,w2,w3],[w4,w102,w6,w0,w2,w3],[w4,w231,w1,w6,w0,w2,w3],[w4,w231,w6,w0,w2,w3],[w4,w1,w6,w63,w2,w3],[w4,w1,w6,w0,w62,w3],[w84,w41,w4,w1,w0,w2],[w4,w1,w125,w6,w0,w2,w3],[w4,w355,w1,w6,w0,w2,w3],[w4,w1,w125,w0,w2,w3],[w26,w41,w4,w1,w0,w2],[w32,w41,w4,w1,w0,w2],[w4,w1,w6,w0,w27,w2,w3],[w55,w4,w1,w6,w0,w2,w3],[w4,w1,w46,w6,w0,w2,w3],[w4,w177,w1,w6,w0,w2,w3],[w4,w1,w6,w0,w2,w74,w3],[w181,w4,w1,w6,w0,w2,w3],[w4,w1,w44,w6,w0,w2,w3],[w4,w136,w1,w6,w0,w2,w3],[w206,w612,w1,w0,w2,w3],[w4,w1,w0,w2,w613,w3],[w338,w1,w86,w0,w2,w3],[w4,w1,w86,w13,w0,w2,w3],[w4,w155,w1,w13,w0,w2,w3],[w26,w4,w155,w1,w0,w2,w3],[w4,w1,w0,w2,w614,w3],[w26,w4,w1,w0,w2,w110],[w22,w4,w1,w0,w27,w2,w3],[w22,w55,w4,w1,w0,w2,w3],[w22,w49,w4,w1,w0,w3],[w22,w4,w1,w46,w0,w2,w3],[w22,w4,w177,w1,w0,w2,w3],[w22,w4,w1,w0,w62,w3],[w615,w1,w93,w0,w2,w3],[w4,w1,w93,w0,w20,w2,w3],[w4,w184,w1,w0,w20,w2,w3],[w32,w4,w184,w1,w0,w2,w3],[w4,w1,w0,w334,w2,w3],[w32,w4,w1,w0,w104,w2],[w25,w4,w1,w0,w2,w74,w3],[w181,w25,w4,w1,w0,w2,w3],[w33,w25,w4,w1,w2,w3],[w25,w4,w1,w44,w0,w2,w3],[w25,w4,w136,w1,w0,w2,w3],[w25,w4,w1,w63,w2,w3],[w235,w1,w13,w0,w27,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_21 : LevelN true s16_T 6 s16_d_6_21 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1103 [17873139710977119711,14231873241868661085,9080930163929505617,16149435337841443301,17802572035174374993,8006825664267281768,12721584687776325536,17866306766026170117,5617967136058539853,1091523713957754511,16111649518089271128,3121379346583410725,1432051461675417119,324952554916521130,12251962634889492138,11991491839652506279,17922281441941043383,12318716531880653149,7257077696836250199,4201288744444782197,10055259967560873183,7799665606926614007,14590160874257891767,10312667190122470897,13020949631574158123,5140096100677317810,8888000383790901845,6941629513642624400,16110042122853152554,12471557719602987061,1979547401536560628,1779388832381816906,16089826051630167947,12295310270661282341,10050543063205185703,11569778398332994939,1192183917526611898,10415572431467416336,12462831380653914784,13310294665158240170,13221346642491596664,8820382912849244609,12913852817930365066,17243704362585074328,12063604679901939370,8424567347166437286,13230517951598737305,2728970422030383729,5942117200686759419,8865641390187218873,3119652361187078836,10439138682878549835,6163268597015029075,7303002778978593113,12511758095970590565,3130606014377064987,16117040501979116215,12445779699910877475,17428757344592560758,3620325324256577467,7664199272594824692,10819733218140009255,15585457730425396128,8872771454480053928,17464384105242866551,8247961793834304479,13221171174498669947,49733123641133882,12732574119736463300,12949039886264648848,9359965142465688500,13380395189802272390,4901673353505716656,12899505657804492299,3881893099643405104,1393976081404022259,11880218971453542549,1414139437146179000,4878162225043056010,11665813059090991931,11723582461799126598,17428748186459452895,5679802627436688063,17696672493275985375,2656915139138355245,12693736257193467391,206992938112507653,12913317572483465137,11880367312352993727,17456597031900438010,4466079219850978141,185211819774647122,12257499643943498656,4085893921016323753,423174657924608795,3682595096788416106,4613658417805341492,6365473387895389257,14077681069034394038,4272573833438058504,2185009034414467915,16110898167832602728,3130766268142353717,1993746159986156121,3202537030372301670,14363573991936217527,13134264323527849842,1957371161875963777,13212758781177391462,4421720607808850593,17297810578146723295,881]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_22 : List (List Nat) := [[w55,w4,w1,w0,w27,w2,w3],[w4,w1,w0,w27,w2,w101,w3],[w49,w4,w1,w0,w27,w2,w3],[w4,w1,w13,w0,w132,w2,w3],[w235,w1,w0,w27,w2,w3],[w4,w1,w0,w132,w27,w2,w3],[w4,w1,w0,w132,w2,w3],[w256,w4,w1,w0,w27,w2,w3],[w4,w1,w13,w0,w232,w2,w3],[w55,w4,w1,w0,w2,w101,w3],[w55,w49,w4,w1,w0,w2,w3],[w4,w1,w0,w232,w2,w3],[w4,w356,w1,w13,w0,w2,w3],[w357,w4,w1,w13,w0,w2,w3],[w4,w1,w616,w0,w2,w3],[w617,w4,w1,w0,w2,w3],[w54,w344,w1,w0,w2,w3],[w54,w4,w1,w0,w2,w257,w3],[w54,w4,w214,w1,w0,w2,w3],[w4,w214,w1,w0,w2,w3],[w4,w1,w0,w2,w618,w3],[w281,w1,w46,w0,w2,w3],[w4,w243,w1,w46,w0,w2,w3],[w4,w243,w1,w0,w2,w3],[w619,w4,w1,w46,w0,w2,w3],[w620,w4,w1,w0,w2,w3],[w354,w1,w0,w62,w2,w3],[w4,w1,w0,w2,w621,w3],[w622,w1,w90,w0,w2,w3],[w4,w1,w371,w90,w0,w2,w3],[w4,w1,w371,w0,w2,w3],[w623,w4,w1,w90,w0,w2,w3],[w624,w4,w1,w0,w2,w3],[w4,w1,w85,w0,w150,w2,w3],[w4,w1,w0,w150,w2,w3],[w336,w4,w1,w85,w0,w2,w3],[w4,w1,w201,w0,w20,w2,w3],[w358,w1,w0,w2,w74,w3],[w4,w1,w201,w0,w2,w74,w3],[w4,w1,w201,w0,w2,w3],[w625,w4,w1,w0,w2,w74,w3],[w4,w1,w372,w0,w20,w2,w3],[w4,w1,w372,w0,w2,w3],[w4,w626,w1,w0,w20,w2,w3],[w627,w4,w1,w0,w20,w2,w3],[w4,w1,w117,w0,w20,w2,w3],[w4,w373,w1,w0,w20,w2,w3],[w33,w236,w1,w0,w2,w3],[w33,w4,w1,w117,w0,w2,w3],[w4,w1,w117,w0,w2,w3],[w33,w4,w373,w1,w0,w2,w3],[w628,w4,w1,w0,w2,w3],[w105,w282,w1,w0,w2,w3],[w105,w4,w1,w0,w629,w2,w3],[w105,w4,w227,w1,w0,w2,w3],[w4,w227,w1,w0,w2,w3],[w4,w1,w121,w0,w228,w2,w3],[w4,w1,w0,w228,w2,w3],[w322,w4,w1,w121,w0,w2,w3],[w284,w1,w44,w0,w2,w3],[w4,w202,w1,w44,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_22 : LevelN true s16_T 6 s16_d_6_22 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 1135 [16070345061089277285,16383517920953677314,1964732969724894708,13209822349466121248,17536436559838000081,5412811360121714055,4783913440618340333,16080994483581168427,3459680066479587696,6854246029220905695,4272574039597728804,12007798532354651979,13228629376040820598,13331463422447935186,2638925917266790832,2450316497001930228,6769010338493846687,123072123385262116,338813080828576479,17773070963532192542,11480015784718616845,11480538443817518339,4270455068410463556,4918407657742351179,6134558440680605467,5053711359640057122,25614246642453094,12732805551466680727,17524371765847318896,8232784289517060941,16523134029445006047,15843714003076543176,5437168238833646406,6070964458185257671,4281633814229566856,16461865296390828980,2748961889657824401,6771214039425124388,17601303053393391940,12733716875575400013,2429740865006199104,13207715526500136004,7395606065527073908,3881949459433149514,5618372594701020283,16480275997721824245,7397303273490430720,16172526317538398218,12686944376078065521,1961300449016526593,4877875259243567987,11836714038341618491,12909711440845497444,12962314507178978106,194792827638710962,14358639752930079408,8410273547175031730,9823547494104442407,4799442306714033013,11989816024310172475,12929840783658878208,893414801489935866,5421001017969008455,5034974071963798331,7225504588831867975,5818868718793794598,8241705341389258231,3110698075661429592,16077335307762923851,792645646345844805,12975678961315497439,7307285785075823544,10500802811336990277,7738428070040918442,7303436390588723210,13066499801710059621,7732875202568594694,13138889847390778452,13079973621702272854,10690965296084904710,807001347754502922,13428113377301411359,5034790374154001910,13414923599724436986,4878596568936045510,233611810886601531,7319505276012086751,411347453653447766,13427119158838032900,7078316114366018486,12682233880844173350,5034799263036542981,12757302730642098957,1202760926613618160,9418116581619549099,4270005377405673355,12806187931623177035,5010342692480492136,741423475727473572,11614208166548536498,5423657439951338308,4776435405755313131,7531815464146854498,12252907962610797348,2242306489395229921,6769214249599189267,1359838683744973812,307491382676971005]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_23 : List (List Nat) := [[w4,w202,w1,w0,w2,w3],[w323,w4,w1,w44,w0,w2,w3],[w630,w4,w1,w0,w2,w3],[w4,w1,w63,w0,w278,w2,w3],[w4,w1,w0,w278,w2,w3],[w631,w4,w1,w63,w0,w2,w3],[w285,w1,w99,w0,w2,w3],[w4,w229,w1,w99,w0,w2,w3],[w4,w229,w1,w0,w2,w3],[w632,w4,w1,w99,w0,w2,w3],[w633,w4,w1,w0,w2,w3],[w4,w1,w119,w0,w374,w2,w3],[w4,w1,w0,w374,w2,w3],[w634,w4,w1,w119,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_23 : LevelN true s16_T 6 s16_d_6_23 := levelStep_fast (nl := 1143) (nx := s16_x_5) (decHints s16_P 283 [13311535348849527611,8226462893693626545,15910269405081393285,12339320779022661800,4268006054164673636,9824359182864770728,11502670501602066437,4270568056518887952,3737788974185624500,5076797476985031410,12734501720844428390,15266995894193074361,3680951567406641330,12732432622119750404,12989626739336764912,1984945240468075699,5774182373656798859,6458948135189890440,12686160055557835443,8224698965621875635,1004313736447547525,12523139080427453033,12991542744383206466,7089301461297708724,14637919682301158980,11142428]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := ((((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ (s16_d_6_3 ++ (s16_d_6_4 ++ s16_d_6_5))) ++ ((s16_d_6_6 ++ (s16_d_6_7 ++ s16_d_6_8)) ++ (s16_d_6_9 ++ (s16_d_6_10 ++ s16_d_6_11)))) ++ (((s16_d_6_12 ++ (s16_d_6_13 ++ s16_d_6_14)) ++ (s16_d_6_15 ++ (s16_d_6_16 ++ s16_d_6_17))) ++ ((s16_d_6_18 ++ (s16_d_6_19 ++ s16_d_6_20)) ++ (s16_d_6_21 ++ (s16_d_6_22 ++ s16_d_6_23)))))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append s16_l_6_3 (LevelN_append s16_l_6_4 s16_l_6_5))) (LevelN_append (LevelN_append s16_l_6_6 (LevelN_append s16_l_6_7 s16_l_6_8)) (LevelN_append s16_l_6_9 (LevelN_append s16_l_6_10 s16_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_12 (LevelN_append s16_l_6_13 s16_l_6_14)) (LevelN_append s16_l_6_15 (LevelN_append s16_l_6_16 s16_l_6_17))) (LevelN_append (LevelN_append s16_l_6_18 (LevelN_append s16_l_6_19 s16_l_6_20)) (LevelN_append s16_l_6_21 (LevelN_append s16_l_6_22 s16_l_6_23)))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 1290 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w12,w1,w0,w2,w3],[w5,w9,w1,w0,w2,w3],[w5,w1,w0,w16,w2,w3],[w19,w5,w1,w0,w2,w3],[w17,w5,w1,w0,w2,w3],[w5,w10,w1,w0,w2,w3],[w5,w1,w0,w2,w36,w3],[w28,w5,w1,w0,w2,w3],[w14,w5,w1,w0,w2,w3],[w5,w30,w1,w0,w2,w3],[w5,w1,w0,w2,w3,w11],[w39,w5,w1,w0,w2,w3],[w7,w5,w1,w0,w2,w3],[w5,w1,w6,w0,w2,w3],[w5,w1,w0,w2,w48,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 918 [12695448385953155885,17343695378147132144,17429176461882755989,15879422956023394229,13401199382603209202,16428357272536391435,8001668380112650079,337834863375351986,49539654118678462,1053561941635473152,17511385889727242288,12624908291943363348,3506950279982425333,3505475079994416688,219888238112813827,17309290519132652788,3850389630067147846,3546144022343912222,12698750513254167345,792637030582471428,865217871305175040,16122339117240872961,17501237672442462688,17973688231114309738,17731199352291684262,4611742362238970125,12653690759129267311,940812041828790090,6907692649787961357,14356176708688139,18135784934353404931,15777115650679894900,12703251229368143769,12967323195252165379,12667383000873440,6773611618429308944,13794735712792354295,13236675214942612465,49551732148013936,795732863897045771,352107899830448304,16069040080650502320,17501196105138850849,806354485496242717,17983209621920199438,3683367117098328861,12683174537082220811,3738052815311537332,1288041589181902848,324039202142761439,7929765124873587646,16190791454349778955,16191354732327937009,13803779118664679281,13038839528783036640,17947998052891495503,2233819512163021853,2274367337101532928,792704178071805696,8120191614729256971,824360303716832959,76925216592954288,4802671102500718,49540025900073008,17794532059520679680,76843768357183232,4746692980918683632,1230240342091043515,941200579859894512,11597280257044118799,4631581696083402993,14131716879347155264,3323180542762220159,3322388870469865951,5409863157515426943,1230345883908510897,16278244433656356223,5111585775126801923,4608576870398432480,5899670374917932533,17490945075179629370,16509616459269979938,436568861405303263,11484443349030471183,18010071874073063690,5696246346440963076,18095191658995974217,12794463852346883969,16632562803133706930,3823401822655560496,11460309800470253374,8435049633053740859,18114005243298527472,18189896378805383240,16102426382171131658,16107114257328420385,3688695143738899521,8205302405489711351,3701733554132347889,16405262191855878079,12912729649847070906,2164962813890474803,12103845167128326915,3511087021763460943,14376196623244811]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w22,w5,w1,w0,w2,w3],[w25,w5,w1,w0,w2,w3],[w5,w1,w13,w0,w2,w3],[w5,w1,w0,w2,w3,w60],[w26,w5,w1,w0,w2,w3],[w56,w5,w1,w0,w2,w3],[w5,w1,w0,w20,w2,w3],[w5,w1,w0,w2,w3,w106],[w32,w5,w1,w0,w2,w3],[w67,w5,w1,w0,w2,w3],[w15,w1,w0,w2,w3],[w8,w9,w1,w0,w2,w3],[w8,w1,w0,w16,w2,w3],[w19,w8,w1,w0,w2,w3],[w17,w8,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 916 [795878321826083763,8205289143735136435,12912784450798018745,839672775127535840,807001072088619787,806338616962207967,12717940037748044555,15346651106755939312,17343893276557702463,16373735711390102392,3328216417944220594,12336270818992665453,3652223847792769251,10086728218350499614,13195037507414388831,12752803516730379120,1130670566210188211,3106092946105765691,584904391165917967,252728417503511007,18261862671470330335,17379917748108211002,6857608182566928163,821939872501272849,3713250841639979819,3679743344892917235,2260646694983766315,17501854228111102766,9358216340878129451,4287953625174453785,14419949730473783582,17446682427061744353,16073650207566452765,12759140783371656833,17501900881935667472,17501294856099733281,9194698833361415969,4075546277783462293,3725289685185016545,3679740182582648624,10588861651462860979,4481417251927240977,2158138066500002271,1373901227725761364,847222848210276651,12948055771961146399,11741131327134220786,17703581908325232907,2962788201027694546,13196376697103840351,2950616109464383664,7574477712387313451,3130196041898889695,1228093880618003217,12889722194507116721,1202807520015498000,16193157524184666591,16193134322923875857,798032250626059793,1258176907398132705,14492015779880244145,1230345941901312481,8498490278044308687,8002346189061578507,8770471330234445330,795865820203256587,17357070535351823895,12685297900512344349,806391380053810416,17343556852014510259,12731969823029924229,16192780365143716592,12759456272922776241,64089480802382002,11190041692898238943,688774361288849840,700487721320123023,10155821797469452239,14959722017069048287,16117522912705715705,17993483458824762289,13537885351123655612,2157259543322390021,39157938661621883,14973617403447713283,3583615419348359997,216662679434621723,12914919861964672768,3678347926028616499,951156735751499947,18226328209214991107,6637730539331530752,1399526514577519395,10096506004819620627,16155221358111076587,13970056221521216033,16068861870600166922,9080868599079238849,18166956580509277699,12813268478037194467,2159954110774590220,3689490147576585021,2428033167134928896,16099557166894145307,15122961233472067537,3521023728114785545,3675180347329220061,2157414565604426496,4454586816944533693,16082832673916182299,29747445874641]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w8,w10,w1,w0,w2,w3],[w14,w8,w1,w0,w2,w3],[w8,w30,w1,w0,w2,w3],[w8,w1,w0,w2,w3,w11],[w39,w8,w1,w0,w2,w3],[w7,w8,w1,w0,w2,w3],[w8,w1,w6,w0,w2,w3],[w8,w1,w6,w0,w3],[w22,w8,w1,w0,w3],[w25,w8,w1,w0,w2,w3],[w8,w1,w13,w0,w2,w3],[w8,w1,w0,w2,w3,w60],[w26,w8,w1,w0,w2,w3],[w56,w8,w1,w0,w2,w3],[w8,w1,w0,w20,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 926 [337834863375352752,2315378567257907275,2157224427671134688,16275728682146988574,4475999884123708930,2158879945598562786,15687075570626191214,12947883033846133938,4098802658192073251,8215320114046820151,16005214121836281743,11169097500702204383,2509238408314222543,12474390863505197488,17428666545730675202,17506018547077340960,17464710817833238301,265712631449546525,3458783274522972574,17302864954862202880,1225363970915864349,14180412319478968321,12759468441321020916,16068857828578759346,1107354508860525473,1851325866356849437,851707059246068191,11597860864083751019,17777607624656625137,1297844906791731245,206905196490710830,1301841648738577940,1225282224836918046,1306573170118037809,1231737656768852242,16073397741577705440,207002217875372290,17730455154429275643,698829811746590765,15122853426078397967,17299134527543717366,17450089282917830957,436600687428575533,1231188066828865280,1139135892965166864,4255044418195935,13047736541482385681,17489468428534021051,17488243793736073517,1095143349130731821,11185601864955279797,12914550445496841035,3310279538427194665,16100616255485173697,13745512951286183121,17433961021791395617,16109426440107171613,16136729479314547730,2462889703315542050,3615812371120600546,1103649237170516514,3798456338211999541,17532780758567177069,7074580119793234768,17992407736531755743,16131082424617481180,3312963636965538545,18024214477619208785,17569155657265820205,15267829518310826541,17992895794603302438,4373522570934412188,12943390214528499,4549444182073869023,3797461596225155807,16285916834970141499,3665702709085262385,3617021829595475506,14924350693647814446,2815558733557465823,1130670817213099555,12750731899064487739,3535640415622640539,3665704894098778897,1976268739663048180,2157701086928902963,3310903427838585647,12834116742769873281,16076499602703850274,1238840791508139298,4237656569632961329,3328506544134676766,16230724527531090399,1374692395109769474,3665675228475691838,1241619185232056857,1241651122745302939,1814687871143194097,17514811430637015569,16373713795978239777,13178059292577320465,10461284558960456113,3473083570755657499,3725289685185016545,16361876733469843248,3665898408196059681,16378217398900290367,14403038472792379665,16369196148585263296,2236928992656691477,11172123484923935164,1418998487681047307,17994609065693680203,15122820496095305672,3100359194753827519,16074111169986441103,3310913266287055874,2534141402971073521,1309158993568146143,2233826]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w32,w8,w1,w0,w2,w3],[w17,w4,w9,w1,w0,w2,w3],[w17,w4,w9,w1,w2,w3],[w4,w156,w1,w0,w2,w3],[w4,w9,w1,w0,w2,w141,w3],[w57,w4,w9,w1,w0,w2,w3],[w57,w4,w1,w0,w2,w3],[w4,w635,w1,w0,w2,w3],[w4,w9,w1,w0,w2,w3,w154],[w58,w4,w9,w1,w0,w2,w3],[w58,w4,w1,w0,w2,w3],[w4,w9,w1,w16,w2,w3],[w4,w9,w1,w0,w2,w36,w3],[w14,w4,w9,w1,w0,w2,w3],[w4,w9,w1,w0,w2,w3,w11],[w7,w4,w9,w1,w0,w2,w3],[w4,w9,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 908 [17370730197804585905,17370719186846819373,11202124294946698285,3004105120172448523,17924854114906464545,17501302753515740445,2166761669608517933,7358325096169267730,4912858525324680102,121709776869942496,12007694280722255899,13143192586955433638,17416575776030221924,2163342868772844589,124297877720532582,6615230057604755515,405569158798767840,12079140863436392453,6588205190841481947,16148500913390346331,7711746817033089569,434067406694133232,16076621117819580858,14136218714406284098,2162216836404535067,7218700773226848283,13960669420451160502,121597582314963388,3310414204286016256,1526141630418104325,13093002172330537402,176233435541845428,76309849523294070,15704141753371809536,17319443046966620160,1005909860838767389,6630899931355864922,3831983221817475504,1953248519305637360,17824151507637261023,13079911208949871917,6178059402977037139,2676639467530702910,5788636273058328053,72345550583872085,4818577481825016576,702663525004746255,13055366128652912158,3313748082145520298,7497582846971485141,1953405749520934400,3310955359363814111,5766065409219227732,17667042858627894469,7124437522257568479,6220514845477124946,6133716146300803160,17317839626241725013,16070444750275084521,6150603360803600561,5056962200945572869,7362810354312031728,7124446480699678524,4496809427468234328,3311836663835374304,3311946590341947558,11340872477030145974,6574698780432936441,16076445159385989211,16148505711562264418,12983299082181870002,13956781547330844326,8277367649912684988,4818750453505515265,14754763106310055014,288236650566725116,25901620064225058,7434868433574953392,16166515291688760031,3310263391041729973,3313734912183390261,3313735409016094855,7695727271372578711,2006122722801934186,17429030637909580748,7395135950142105389,36837054486097402,409828639564169472,9606254068795900974,392621308690585728,16080152984832377036,3311696996501156738,6559687125803643752,4157349239076595120,18060032788804953739,6137834142914210352,12070455169827971530,13238945087578735327,7392709343527200417,28565726886]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w4,w9,w1,w6,w2,w3],[w22,w4,w9,w1,w0,w2,w3],[w25,w4,w9,w1,w2,w3],[w4,w9,w1,w13,w0,w2,w3],[w26,w4,w9,w1,w0,w2,w3],[w4,w9,w1,w0,w20,w2,w3],[w4,w9,w1,w0,w2,w3,w106],[w32,w4,w9,w1,w0,w2,w3],[w67,w4,w9,w1,w0,w2,w3],[w4,w10,w1,w0,w16,w2,w3],[w4,w1,w0,w16,w2,w36,w3],[w28,w4,w1,w0,w16,w2,w3],[w14,w4,w1,w0,w16,w2,w3],[w4,w30,w1,w0,w16,w2,w3],[w4,w1,w0,w16,w2,w3,w11],[w39,w4,w1,w0,w16,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 1055 [13238524960079132858,8897891000156556792,16108103850461560015,12278616572359587744,11980383848357380831,5971521498828168987,16118192711971037089,17851286920369142402,1980312131357825069,10893635436662455067,16730303508380835707,3310621345963322874,2314861265251474201,3312960519540903850,1006167534318313257,12336646768648939130,14636120117458827955,17418272075388709043,7378975227184309549,7374976403250462650,2190896624155661023,18064970731278252723,1007315016794475021,2427922226205078410,16076642503762227739,6734902283847716962,10583221827207328479,12615447990181425591,461814355711428787,1992461693405923925,10583183535739916730,18043225548466085801,13410495536631363373,11593877353459525217,5789562391035906048,48071945372229536,12615448310466067050,13410495549077043380,7379256700882684497,821460986751745226,409996950837858481,16121968135925174107,15649434008239863874,16442062157196222315,2679063584489469781,17908780719421074935,18143821348329559597,3976098999046276141,16098796744950444767,1016631319480627346,17460192632920329420,13092064179573693416,5886804744008218033,1955127531943953800,1948118119019110171,3039351068788982192,13161270930040298267,12689960804733950817,16089723182445495733,11736099208859256226,13375936963348663494,18342938017180725681,6278714532200091608,10821575023969994956,3311978473699531225,919211223337328409,12804298890044922651,17293852400644926961,11652613354704046637,835996009060999903,1016593117927641265,3310622579728718795,14258887227094893957,6582958680359055372,3313999357170156976,12682341257147596970,56908454357424909,2511651394745855408,4616149678548463095,12995987406200259663,12341464259640606393,5279416041318121904,5063812871351483648,2108883248451084267,10377582814511121958,6917581807068120212,10377421309134833878,12889085727043924703,6558848225099575300,16072977634631462912,3314289642514154930,7744834556128047723,4829085491976506731,17602515815973152286,5278221247485207088,3262207410021073993,307376997381568095,3004709590728502020,6561769809636835876,12889179634087779073,43075567109081354,11291333210794434057,14624745284466242761,1445687431725856500,410742752147078863,11736174198237344859,5316952360046596172,18099391189490774751,4907848231536345823,4680442364373511669,17959279950083671686,9292727997331426349,7795151422252834704,1563031842828779584,648528280751703472,7753382362553180048,380198568671]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w7,w4,w1,w0,w16,w2,w3],[w4,w1,w0,w18,w2,w3],[w4,w1,w0,w18,w3],[w179,w4,w1,w0,w3],[w4,w1,w0,w120,w2,w3],[w4,w1,w0,w16,w20,w2,w3],[w4,w1,w0,w16,w2,w3,w106],[w32,w4,w1,w0,w16,w2,w3],[w67,w4,w1,w0,w16,w2,w3],[w4,w1,w0,w100,w2,w3],[w4,w1,w0,w2,w151],[w4,w1,w0,w40,w2,w3],[w4,w1,w0,w40,w2],[w19,w17,w4,w1,w2,w3],[w19,w4,w1,w0,w2,w36,w3],[w19,w14,w4,w1,w0,w2,w3],[w19,w4,w1,w0,w2,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 949 [7358392527166856000,6226319233632910406,52967825564256358,18432973859172859972,17430060582532011277,16089457116875610925,14042148067590667458,11512009168785855566,16625616344798942451,3799546807673895729,17524838349620882235,12914840171242802205,12338632486871235258,16079854441118788275,3312169889152750034,7723108970878987226,18099399223146130935,8097444419654370015,8447959021208284661,3312218503082463967,4230409710536223597,10173054445280092075,12338371740814717867,16130255532362968566,3313192332902136274,14042096292105215947,16126596400281509485,16293574726212517330,7827502078887341873,15793545441275720478,7981187351532651231,2189517649693045534,2158151469336581045,5901437702384102252,18008256591766490968,7301790946752559917,18243507205436670206,812352163855357542,409858082019745724,7124490161328611163,4629908177623772109,14271552060472410847,14275898381432765547,3327586986044908891,2502915981022316118,11437332083674286167,16999708777920565433,16797189356095124368,13360325285345756161,10774960113503251966,13156741389691530745,25714319675857310,10800440087291289417,17984676951806745958,8500837997729115693,15693629363081253041,10551140043456331417,13740656983022262050,3311530024388377269,15451490656099153022,12532222703340546858,16097267833424700127,1932337881600275808,16265543619834801131,12861486682919853232,714839468382532142,12690701337680152431,16068926325662201267,16094458087068268993,14627725011798658464,3310268925912182786,17685705996949647534,14660868450998079021,1289751448927542455,17302376666992722399,6800973090696261165,5901451640857100776,13969889745557566779,5788732273458873788,3310291984875593317,3399643039678722063,5931897462089733381,5705486050087138015,63083312844844533,17316440974564134384,16639127122150677533,500707721208848209,17694411992836076255,11974502905285091117,7349880845473547238,3311499422431633222,6597220714606157791,1090277434325472,2823190377683616846,17362184708555667712,16166515348294627117,914230840320701875,14681114433308979403,16068963002809975775,17583142616001458947,17942466398364169773,9164246842194591277,17709293592840439216,278942098773163821,409827979447619013,17325415867708627968,7711321451883429949,3311562481304743408,481604746780459055,11240990947915356928,16130783083626511856,11546656171165862147,3586386729099228]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_6 : List (List Nat) := [[w19,w7,w4,w1,w0,w2,w3],[w19,w4,w1,w6,w2,w3],[w19,w4,w1,w0,w20,w2,w3],[w19,w4,w1,w0,w2,w3,w106],[w32,w19,w4,w1,w0,w2,w3],[w67,w19,w4,w1,w0,w2,w3],[w17,w109,w1,w0,w2,w3],[w47,w17,w4,w1,w0,w2,w3],[w47,w4,w1,w0,w2,w3],[w17,w4,w1,w0,w2,w124,w3],[w361,w17,w4,w1,w0,w2,w3],[w17,w4,w1,w51,w0,w2,w3],[w4,w1,w51,w0,w2,w3],[w128,w17,w4,w1,w0,w2,w3],[w128,w4,w1,w0,w2,w3],[w17,w4,w1,w0,w2,w3,w153],[w290,w17,w4,w1,w0,w2,w3],[w17,w4,w1,w66,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_6 : LevelN true s16_T 7 s16_d_7_6 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 1122 [16145695428573150704,9835962616139984961,13897015559940932944,16126206436227401315,4464125924512500995,16415061948139044880,16086400557491699184,16584054902078465952,4584910347180683063,13970144182505485227,4229999412978596543,8876944450448751531,14662449072874722271,10393735884751993803,17659704194875252603,16105221873853227325,1228299216778737939,7308158887186643979,6613091210479233980,17679945251773948533,2158825501294124950,18387629706153352973,16091429572838289596,16099179807752714755,14826110256337897747,13371664141082737853,6417498116275876396,7089277927042642655,13031851416228772111,6614480557722766524,13696536137351010587,14658957164028165308,14671917021974457526,9932691443373950568,4466937536177006237,7624609346514837266,12758905263131314646,9844120166082595280,16090718211122616792,4466948341847347665,14752875154003713793,14637582657484711469,57155207683271858,13597814091711118512,16117762282200281100,12731976020134770211,12492055371667132849,12803979975205771400,14635291680271613116,230610525359954990,12732814258991920128,4465761300307394033,15042653848017433762,629888428284903424,3461210424901623691,4195736647549071363,2612573347709401658,16088226779651464000,5278698164272647971,2584937836129596489,4463547048061977671,4941737570216657939,17920865549144066843,3692380724516309808,4465914155130698555,6082659076346548051,1120064553675752585,8697807538123148195,4818755632581775243,12977675706814127174,8798807255051091441,11176539112879803034,1953413364777163534,17357350306873995700,10013810804789025641,6619476721394757855,14928854085281101232,4927055272337228827,4625465380433376223,3737781931792338267,13351274814673648202,5351473384902269760,5280835823738765860,3178261824362033588,12806024983020226207,5134911832668090813,14068666566826999287,12674041884821413659,1971175574729681401,16076473395572316941,4464274932649541106,14352034093210507763,13203151396695140850,8270662159138503540,14369288178137691948,1974584027648568434,2012878126290780895,2611515054620537271,17673214846922081247,1004784810256196669,9346503110530299722,17415902736158104455,1980934839401415741,313859284607975863,11834890588377793757,12974355150043562420,1964049530128317944,12804935868863471508,13063617973558330440,2257782210611623252,6150865817519150421,3129190262295588651,5567539046514812190,14259834176564778011,11068198479138460063,4465685390704425420,9015636449987953844,1124094166679965919,4464763410584044616,962433665837275620,18036709658854229083,1244282241848444221,1966459276815731521,4905895509962801588,17946329504003951387,16111661322883517197,5635093403568936002,409995882603825493,6944633148786466651,3737889148141369753,45705927583]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_7 : List (List Nat) := [[w4,w1,w66,w0,w2,w3],[w17,w4,w10,w1,w0,w2,w3],[w17,w4,w1,w0,w2,w36,w3],[w28,w17,w4,w1,w0,w2,w3],[w17,w14,w4,w1,w0,w2,w3],[w17,w4,w30,w1,w0,w2,w3],[w17,w4,w1,w0,w2,w3,w11],[w39,w17,w4,w1,w0,w2,w3],[w17,w7,w4,w1,w0,w2,w3],[w17,w4,w1,w6,w0,w2,w3],[w22,w17,w4,w1,w0,w2,w3],[w17,w4,w1,w13,w0,w2,w3],[w26,w17,w4,w1,w0,w2,w3],[w17,w4,w1,w0,w20,w2,w3],[w17,w4,w1,w0,w2,w3,w106],[w32,w17,w4,w1,w0,w2,w3],[w67,w17,w4,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_7 : LevelN true s16_T 7 s16_d_7_7 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 1131 [6103850092853096235,3142701043997259067,4818681749917852958,6043710113885982612,6221228467164239251,6043639738527031519,6043761389156128085,208719458840461559,16071468962994827355,2603537380162777522,2683576701916798834,25614226401844480,12728648025254176352,16119858542245773325,6600970012855237715,1964170062944537348,2469703437357499359,15276686798899201606,12689740776655750589,5063931909703484417,766420193740361734,749286447328005376,17671544457199063044,1954005543324509151,12836427941652676608,12682195090839876017,3527515746250791685,12886403847829997094,4765446123643072581,962433952258473463,16115117937276027995,12474395138484863027,10497961495349342431,14041952058787060484,9598364846774026389,1600893073219672,648528259277458022,309920459499241481,5226503526962981696,7531259261285121525,6612707003072463972,4615421816882413659,12183993961220213184,2755629328703503860,16109375984212786681,4463096962204175026,40532470024650822,24916394814040976,5081843002327500208,5048258178702530184,9819364779812929540,15925954295212561736,1966458815115583972,12629044290976628212,13092915056031429707,10394390763570725893,12367895456898245599,3529210657859349357,8794956817066246698,11658258394898375338,6558842545344238559,16115014935240372659,17755059477427130147,4466051745148814653,5336196708309821078,6561000975722914306,17340163951775767818,13131927629532407357,7666827762259962787,7757524983666057898,1961995694935195130,6043661832743211487,17555332216960491965,6127293015461750448,6172333532025829994,626481592227377535,11873245611715452836,12008395266232022630,18061765926182828571,962539229488376333,11886193437417736795,11774128657237996016,11653743972663402769,13368159194222994715,7397841432597803448,16302451285579133110,16106048726862929675,4464965416742373792,6860071879612740854,5827617190929965685,5827654747958565647,851165897350721023,17773284264511403012,3980604225152751421,1265706905848887702,1955285414554831761,2603806759966759045,10383923711240436114,124298748354386909,12066233653477719545,9550332828635477670,8349473089216831385,11125756143389596425,833466719327441119,6378629962502084447,15679780241333673881,16076473136951533209,825248629992925811,4903804385186634523,861610235563501216,13740958211025998107,16106268133218722017,1953155129446346848,37305]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_8 : List (List Nat) := [[w43,w10,w1,w0,w2,w3],[w4,w10,w1,w0,w114,w2,w3],[w38,w4,w10,w1,w0,w2,w3],[w38,w4,w1,w0,w2,w3],[w14,w4,w10,w1,w0,w2,w3],[w14,w4,w10,w1,w0,w3],[w4,w636,w1,w0,w2,w3],[w4,w10,w1,w0,w2,w3,w96],[w45,w4,w10,w1,w0,w2,w3],[w45,w4,w1,w0,w2,w3],[w4,w10,w1,w0,w36,w3],[w4,w10,w1,w0,w2,w3,w11],[w7,w4,w10,w1,w0,w2,w3],[w4,w10,w1,w6,w0,w2,w3],[w4,w10,w1,w6,w0,w3],[w22,w4,w10,w1,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_8 : LevelN true s16_T 7 s16_d_7_8 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 951 [6775843618528997376,4463067479307187503,969363535909814471,8493801258379108096,17800545631148667871,16084674180957542461,12817297319125546115,7367332295429815818,16070462269636325595,9042411609064835,9058854171388797163,3288436408993439707,15829268237221569243,10711106739439024,4463658732147830786,16117447142485205688,1004831338222587267,17429171548634406986,665953268902455357,4465065309371478016,4464074243713523497,5425511599915118665,2322515287316908891,1959340715847100123,9697340002076309158,17294080887085064074,17319536872064567821,12702981047828815389,17301433392264403717,11042246333622708285,13348090652226305530,15841761311579831738,12690010419490624479,16104229199771884293,2233814268626366627,12826850010518593024,652603989912724005,2821349204442653663,4765453965649271552,16089740737892970911,153688627384763811,13076832610207129566,6178059402977037139,11808250641982050366,6149578289458068984,6290486846351037920,4521318311460958,4463067623099073968,14448075992825983064,17302867016109370378,12450832270814587453,8248199483821499359,9271818742631432194,4466935022785339394,16205989893178009578,7511426798937178801,14217910469117165040,16139280323702365706,6301296599460868275,12949349441202771259,6221253747416781395,12744995984054137823,6557997525661406552,3124097032363378096,16072118773952633685,136561809224829523,6175525511449230837,6319640092247056158,2440988526926245344,3315214878594293536,12961125204627141599,15798057519313530411,282582288695778,17337732689992999003,13859969141823277373,481899053809614330,14114276000820931630,14822124689062378992,11021144790269370,17315282776393188784,15842489476701772861,1589522209476887519,17310761669667852304,17318733677118658877,13835228745800135997,4465534395167404042,14114206731588591516,14370276898101065532,2467442573039393538,461348491234434855,16115962386871986022,17315001323899484819,8894733424010976317,16103402388512236155,4464037491606695875,17841869704196853751,16688948180526326301,8224184741011419842,13193848606837845495,16075948473634536957,9197440581849019027,12885888275523359711,15815369867894013431,18103898465332329435,5565876440567897979,4466927426523184631,16078568916923898749,801123623353854419,3511037842967510515,836275284359569307,13380398661615280027,13176401258949425584,18138878617760030573,15365716495064675295,16108318135589003259,241605835340499]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_9 : List (List Nat) := [[w25,w4,w10,w1,w0,w2,w3],[w4,w10,w1,w13,w0,w2,w3],[w4,w10,w1,w0,w2,w3,w60],[w26,w4,w10,w1,w0,w2,w3],[w56,w4,w10,w1,w0,w2,w3],[w4,w10,w1,w0,w20,w2,w3],[w32,w4,w10,w1,w0,w2,w3],[w4,w30,w1,w0,w2,w36,w3],[w4,w1,w0,w2,w36,w3,w11],[w39,w4,w1,w0,w2,w36,w3],[w7,w4,w1,w0,w2,w36,w3],[w4,w1,w24,w0,w2,w3],[w4,w1,w24,w2,w3],[w180,w4,w1,w2,w3],[w4,w1,w13,w0,w2,w36,w3],[w4,w1,w0,w2,w36,w3,w60],[w26,w4,w1,w0,w2,w36,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_9 : LevelN true s16_T 7 s16_d_7_9 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 1092 [8532623055309354416,15942176242878382198,12428159119186329719,13234736472376819191,17417502678356995194,15398897239533795645,9502368862384041397,2013596176966856945,5628925247073530079,15267014727574466783,16419844844627574271,4465994840899051266,9839419465519914858,4464162202660746207,16070782867334225742,11808186554176634179,8848106261021736438,15267041374826772258,3639998380065344954,2161463027578237233,13165910329710808926,4466923853110996413,7411532662818838985,11016895247287187040,16419857819656350571,15829043126984375737,3292820438970644254,9226398879535127468,14474074408779492480,13883733701063388298,17571879654455447034,16077585769318791229,2013380483419798049,5277645258580949531,16107276648584920570,14491206560071504563,13636327736110497274,433952709530082220,15807902835439173046,15784467929979948470,3404149413905283035,3545603801449816027,12745101312162205169,12736404806239657468,6378606127335978605,15815021145701069791,1662023709131254830,8919130734251934407,6307300655473005535,17572770144533828213,17806712887770865523,17573005595636612157,411428623298799477,5789509859614881800,33635426341478256,8120590980985355703,8206170336761943903,8685320695929763741,14114189363407175157,874225260103365244,381599522773760,4656508679533758729,12627512851813707273,17572935861840854521,17583942680491610124,12732808324404281808,10395504668346440453,5689136280196039744,13330740658720164292,5617232930180682817,5197239685759517200,5947076434910791048,10406448754625179138,1157425495076504479,5618522048927105371,16111644818069649728,13381799803656078852,2612567983838507077,2487470717839062050,15140526340006248997,1445679735152294724,4466357039273368411,5189518481284153499,18015769891537749215,9549131612559093837,17992084737608321880,4254577403064212237,795900849368550299,12227477156894251931,11749793284011085302,16122317316462166751,3077048347071062531,351244753254473502,6513016921170922996,16311480258531230943,18014765728632463269,801115256766927181,15784546806429327839,13380392278762953483,4463934606687467952,2174029016100822816,17655482657829286879,1504010195777523789,16581734948137946614,3364434848163020605,14933357895268086590,3027790454218290143,410062921460211486,12768180970710571867,17357361919593299985,12704074027595687437,2457647859946888089,872450716779786789,1973058939877454266,7740448990034795417,13356275373790401427,94005758466727574,10860725830094853782,11623220633945674347,13094507916682499682,5410194557015987641,10530147222607421193,2486595615016148763,10600095966261731225,11114481154572620319,13338423399423218911,5801361]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_10 : List (List Nat) := [[w56,w4,w1,w0,w2,w36,w3],[w4,w1,w0,w2,w205,w3],[w4,w1,w152,w0,w2,w3],[w4,w1,w0,w2,w172],[w4,w1,w0,w2,w59,w3],[w4,w1,w0,w2,w59],[w28,w14,w4,w1,w0,w3],[w28,w4,w1,w0,w2,w3,w11],[w28,w7,w4,w1,w0,w2,w3],[w28,w4,w1,w6,w0,w3],[w28,w4,w1,w13,w0,w2,w3],[w28,w4,w1,w0,w2,w3,w60],[w26,w28,w4,w1,w0,w2,w3],[w28,w56,w4,w1,w0,w2,w3],[w14,w75,w1,w0,w2,w3],[w47,w14,w4,w1,w0,w2,w3],[w14,w4,w1,w0,w87,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_10 : LevelN true s16_T 7 s16_d_7_10 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 984 [2453504140543112624,14687969162393863692,17451975338563292656,13920961537457841677,15043642202057334544,13117966218701959371,17344919420300499857,11172071245537293085,4275241212696501003,279100524964238517,2186589081898705555,6220968492818105567,16073032740056868063,6573865333407351857,2715770651090858059,11531058928595349566,2656844378031050758,11974550370088443649,2684794058235334133,3593610692401879614,3111406931435216405,9359076518835600880,12694239989689606686,4275241212696484613,3310239207612830901,6365083683576999995,2688742594394282064,6153432552840713502,16309084896934120949,54288386696871967,16070257121331359835,5617429234677908658,5618562551691497554,10033451680634119586,2449964450894185954,5617328275353493314,359735230684520402,1224982732080096479,2656853025423945729,370666606331712513,13105574971302993771,7712044927760205237,1975711679290356959,10891824118700907,1229498863978761712,2471895910985371392,6558842311596836160,13482525546647040480,409828205803911970,30130681109229040,3809855404179207391,16078502625584855990,2477580623631493552,17992084682263186982,11172193774770837261,16076613768977292043,3737736433307088948,17848248797954027959,1955164997738500941,10167917731068392671,12750564730141379867,16076473141289869083,13431604708978142260,2591067013620912561,122078433961427167,13773378812082205919,2369374117660151281,12805617073854198194,13670310766410033969,6248894477622629990,7360683557471593695,7749652613978614635,12712423059551006827,13164504090915692294,12827463335715849905,1953192803822627622,1946155063596631263,2616012696790437467,2369368400296363231,3580661987315659186,1970776077693465119,10112824325532924040,13129364464809348635,4962840398778512097,13911914151615269924,13891588761880412976,6582861124851993680,894926636645146368,1973788233251824140,16077301103111388955,12805617963316068404,5617130076906532214,17961726629235711860,16112547817490261069,1028192481505659972,2234559660387467309,4624073941815328944,4629712511750045760,5618697128276701367,15398939915206047493,4707632993692304818,4941737574511624463,4919976844444503947,4986575109009760092,8278873151448029687,4054610818635664883,7368545258634525875,12944435017928478556,6146837711789837821,6558297548404446431,307301265985893808,13557206842240528898,11057830153843864652,92]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_11 : List (List Nat) := [[w365,w14,w4,w1,w0,w2,w3],[w14,w4,w37,w1,w0,w2,w3],[w4,w37,w1,w0,w2,w3],[w113,w14,w4,w1,w0,w2,w3],[w113,w4,w1,w0,w2,w3],[w14,w4,w1,w0,w2,w3,w130],[w207,w14,w4,w1,w0,w2,w3],[w14,w4,w1,w72,w0,w2,w3],[w4,w1,w72,w0,w2,w3],[w14,w4,w30,w1,w0,w2,w3],[w14,w4,w1,w0,w2,w3,w11],[w39,w14,w4,w1,w0,w2,w3],[w14,w7,w4,w1,w0,w2,w3],[w14,w4,w1,w6,w0,w2,w3],[w25,w14,w4,w1,w0,w2,w3],[w14,w4,w1,w13,w0,w2,w3],[w14,w4,w1,w0,w2,w3,w60],[w26,w14,w4,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_11 : LevelN true s16_T 7 s16_d_7_11 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 1118 [17313440973413617476,16101596033487684609,3693209754219923890,5136730168295317988,1085639288335649097,1223084500709341361,11825075370515383519,17966230400888288223,16094244322112653885,5619459754847763028,16073623388333387989,8223647695497132513,16088253484123444447,13436238603347932323,17370185454341896371,13310970308955442116,10023758975586078632,17773650609733431567,5998225593691407949,11592014109594395407,2760135547460384165,3737888497153825957,17415900949444705776,7268588031984001613,7268711275773185524,14581714844712149431,4736208867536817653,4620416532354908292,5504770135299608052,8362669131628432887,16087795611797767391,6144289014209268308,13021405936416487236,5994103341940296532,1005814978635519573,10335245623962719627,16087828596509500095,13526313355098670339,16139934669470033275,6115769911241972804,11063178679790382235,12707767046681631065,8421485151165061525,368804797852535184,16087985900347381172,16101537783522017652,4962812931089187700,5500266533795873869,8594072389150082119,14271336633463305284,10832528848174597343,5284201909876249823,16094463949382569465,14526677398194093537,8223737613946582084,5900475557307184964,17501749792392656187,9594218501748026909,16111068975767674661,16525763073819840931,2676639455719548259,5509958385207545333,12707316326311698252,17944937895605309717,16165817098403969472,290238123189732788,293037441139345673,19788961358826767,2689870869786298437,14979499319368385576,5021613648465212862,650400987009119277,4951512049966249028,2554912387286490972,5623293751267959844,12700276434561527900,16111644780483580181,674132592983803236,2919502599240736912,14142535314850267173,6091263975258120003,4900462051699569669,8368290976994641348,16073098529992434911,289452130966025408,9574546657128759483,2670414313472881552,11574363494907181634,1004996941989766759,12694652793499273115,8359281181067795205,3311298349159765215,8751183342935990119,16102449386803594463,6582858644489004448,9574379340055922432,13201322503079883299,1978881748136849642,14360280730133095647,14371794947356652066,6980353413233123957,12806846729770963222,16098202584927393089,16111713396694402948,16098747963662491220,459612816765639600,459612555450888283,9574383998128901620,16076560109162483196,11490054458989199140,1816579648881369721,6753530711951751441,7369694286699906440,17023358074444111769,5618529404333000112,11066964504483202057,16112054868297021788,13331663008679166612,17943537192426386133,5282150144993093133,7681207969451709337,5700987123954010534,2634561154030060]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_12 : List (List Nat) := [[w56,w14,w4,w1,w0,w2,w3],[w14,w4,w1,w0,w20,w2,w3],[w32,w14,w4,w1,w0,w2,w3],[w4,w30,w1,w0,w367,w2,w3],[w71,w4,w30,w1,w0,w2,w3],[w71,w4,w1,w0,w2,w3],[w4,w30,w1,w0,w2,w637,w3],[w138,w4,w30,w1,w0,w2,w3],[w138,w4,w1,w0,w2,w3],[w7,w4,w30,w1,w0,w2],[w4,w30,w1,w0,w2,w11],[w4,w30,w1,w6,w0,w2,w3],[w4,w30,w1,w0,w2,w48,w3],[w22,w4,w30,w1,w0,w2,w3],[w25,w4,w30,w1,w0,w2,w3],[w4,w1,w6,w0,w2,w3,w11],[w4,w1,w0,w2,w48,w3,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_12 : LevelN true s16_T 7 s16_d_7_12 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 1078 [7391778463074862662,6582863616314558044,1005929042669487104,382226600693724006,11808258342689442867,6980390435097697719,8808468441643032055,13356715249964998412,13578964338323034480,613765486740917751,200222684615092053,4621378342048084059,2830676053191970295,17710133190698786594,9548320476966132045,6558724850669641591,16070885765512888411,2461139465894918804,15502082544086619915,6307440066442878841,11034425064739665119,12686657743831245351,7642038305078267989,3337176154339906965,11354946120050408463,300557609228620,5618606214431671897,6174435432812021225,5617494349510694224,5616170014446977273,5434171249308751130,4268051586095995723,11880396128671918464,10760406687835365811,16068850350442239654,13254620393854666400,22618425761159941,406695699838705673,18044320557632671221,6455159826671172173,12754475644117602309,10777714128191816981,6125036780557676767,9812881860157132277,13905286096961409285,5766112227607858681,6437149482530746368,4252212786532507438,8257353972497206107,8555236150982178818,2967412167194332662,8867007126232388903,12707908132305307056,651057143209463285,16091619089211392144,10760675484892953252,9821093518587811159,4521196461846104,3339569048388108545,6776409867795010783,17416790898594784479,9358769064171875149,5766114188708545902,16157593815818587632,16094543406740505989,12946500826424014516,17848047926763292666,7786151713087397661,5618439407526026268,4201289548137624987,16212858463156938346,5616212271126863760,13962483615137501403,13906006569796652529,12952621654391871621,5497905644574845754,1975790598413681856,5616464432476875791,6226601166179028074,12733048248201431398,18425597495415426059,13902810921365625677,398657510628593228,17963773833123008844,13878129588318637133,12923225693485796852,18125877968757566266,12012987813385592652,16114342221111399647,13482455623088261028,5617878481026108667,6922319376721660955,5888058611144924005,13898039132594149637,12978805350730139734,15690787182412939487,16100974616433623283,4430220376698766004,14704055699977330493,16099260430672993780,7790220670836539121,491396707382260163,4465604764363518980,1016770414010228731,5618743865427217935,14580546490617165100,5618392852339641841,14318836328628690012,10110002588880227833,2049641152828786342,17420418259817776351,1110989114858069927,12918309409325256733,17583190625093921590,7754191109570124621,7040845216440097806,13568771092896689771,7837634903986964152,30235911401270120]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_13 : List (List Nat) := [[w22,w4,w1,w0,w2,w3,w11],[w25,w4,w1,w0,w2,w3,w11],[w4,w1,w13,w0,w2,w11],[w4,w1,w61,w0,w2,w3],[w4,w1,w0,w20,w2,w11],[w4,w1,w0,w70,w2,w3],[w4,w1,w135,w0,w2,w3],[w4,w1,w0,w91,w2,w3],[w39,w7,w4,w1,w0,w2],[w39,w4,w1,w6,w0,w2,w3],[w39,w4,w1,w0,w2,w48,w3],[w39,w22,w4,w1,w0,w2,w3],[w39,w25,w4,w1,w0,w2,w3],[w7,w77,w1,w0,w2,w3],[w7,w4,w1,w0,w73,w2,w3],[w7,w4,w35,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_13 : LevelN true s16_T 7 s16_d_7_13 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 1001 [5093800909563041456,2047990275060221343,5617514344334322539,13164728183182242556,12862043029699907062,7724376010795265526,882135665246186251,16626076954322591595,7668059089157929408,2788408916640210539,7740285057508600683,5617568220455443612,15111413518821869117,206888474778619379,4229791752459715569,5618744604849028523,11271274279239302523,7337735146442628203,8247171552415172123,3313771799253975282,17858143636047388960,17999141079996206413,16068929171226564157,16091898411033162292,16117624358730331076,14394876104942783444,16746783135670029817,1491038020681457425,2167079003269411131,7621233912587919848,4466054514393860698,13208479027658219269,1957414048326722792,14186240069996565727,17401493159528866232,4504128768112910775,18015488383974666975,14114088179489646141,16093710881438217907,5617674621508039620,16095450367108279196,16269237335190175972,4257222415241573302,9358849658904581297,279025462329663262,2788624731538341371,5618076777939646295,7739071767338149943,13167052924615058655,9380578416365751798,12775326426980675902,9358867251117247251,1080980460547297310,3354465798615769096,1967595825634993375,7127061164557709986,7934919334128492986,3310449952527003963,16069380230103621488,10895079575062210,16491951517816520743,16492018449319780214,16102260810850203255,16095445254536071652,9596750278083607268,1649688754398748462,5617605352255684654,139134356887041486,18439108369213097697,12911624358285217613,2056604342783064762,2054143147993461983,2049744376108568058,3312310668920897308,13333195626696073104,7718323472128131559,13262916758047035243,5506559542940464822,13164622505511183899,7522818453935115766,5722785808578426550,73940419305999871,17644939974791927473,16625054579045758640,17644939972945741904,12946629785692957574,64935124049241286,5618639657977844075,6248376999938013567,3312045349338871176,17644837722003303344,12958659788739241649,3920400525447613937,1974296002186947499,4440072006911796183,1111099421891825820,3310215020944052680,5617066075629830080,1255238718291131695,5617489797763372209,6554108915250189727,3099233080924237909,1346948690973778160,76936403086229589,16090795172320726513,6196757310126093535,6537737185764700437,4347036189109015349,5910375625077511455,206901769520094709,16092910131868775103,6148472346280025060,6141990404739691836,13066356350656199813,4348776154544820722,17661743708805385302,17491839184700530781,17676778093209649453,6149671749659881565,5617488767835201016,6150516174130902478,211509780743647]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_14 : List (List Nat) := [[w4,w35,w1,w0,w2,w3],[w7,w4,w1,w0,w2,w98,w3],[w7,w4,w31,w1,w0,w2,w3],[w4,w31,w1,w0,w2,w3],[w7,w4,w1,w6,w0,w2,w3],[w7,w4,w1,w0,w2,w48,w3],[w22,w7,w4,w1,w0,w2,w3],[w25,w7,w4,w1,w0,w2,w3],[w7,w4,w1,w13,w0,w2],[w26,w7,w4,w1,w0,w2],[w7,w4,w1,w0,w20,w2],[w32,w7,w4,w1,w0,w2],[w4,w156,w1,w6,w0,w2,w3],[w4,w1,w6,w0,w21,w2,w3],[w4,w1,w0,w21,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_14 : LevelN true s16_T 7 s16_d_7_14 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 1083 [17632353096995877818,2245978942157741905,1237914986820086693,11901654084851800875,11913538102755352054,423086757764793823,3311212619253990751,13169615631868902572,18040519357700633009,6129783860618789213,13381696202921564876,1179368518705001817,1007598756983361973,13475539411357619595,9242603256156263951,12832408307626890624,6770384391818534395,6380395737627419969,5616751077813594965,5910375666941670831,16069659013164697055,5899454588320281877,9801287628282000062,6203109511577755120,17677830889655892014,6419282590606683725,13211052080868496863,12949901902584307187,17662545217444508850,3130766498838263595,10019931614486801911,9767205740041384629,8561727712209629883,13487822481576254966,18141307475225563762,351205408819367997,8479341715556105143,6274180566647580127,16209393473648176300,14199634073033076139,3629323119205437889,423150511145100767,7377747072818470823,1576101633852048863,17304482850097013282,1013038297072532045,5849599852926791937,2729008054875057679,3311432558317002503,3809900415475244824,12812711111807356404,17894387218831887291,17567341152276361821,16132560157038068317,5616246778054524709,13482482177416049615,17754710060861602594,814572321313063773,12734977997409034060,17312082277638955259,12971531713295418381,5617871876076559867,4376157496889076495,5933646132879997756,13485243892255030194,1084154825022987186,13095266916479550470,12391106763523065995,7740292745295539099,10474794539326088810,2255207534977998779,3313452373656342008,17730108099563076449,16098991314715591647,6772204152290718196,1974102465648648035,1973639397957449183,4376297089848643669,16083853764967816719,4410131578159280240,1995197947783682972,1093053058397574623,16100700653535323132,13033201989900623984,4376157696404878290,12924761614908669115,7306621284187968789,12760371973685863141,1346905116935269138,3337925072480558891,7196536958899582288,6002729876704738806,14077675077882574047,9816830542934189535,497824718062958047,16081824536113087880,423168369186344948,10311578345750781785,9430289237776756241,7155649901131021460,6036853058427837945,5931844227456913745,1346902786449756718,3103350769184746283,6354001492035900127,6297122926919402207,16121685708270555182,2729004584191021188,6769728978245368766,5034794037299742724,6379349275677120641,5961459712046466527,3312082773303451122,89501793460019633,13773660895312625145,13234736473441172411,13052240379610422024,12263577396617128120,11658224241318990815,4926368670234592735,18048925491590242464,17846211044901016669,8385125460622491448,16077126218976769295,5034774920461941778,16115150905703522211,16125189020386718771,15267045317102182931,2729105842749263346,596128455758626486,11843897031751876029,7067237853930216946,2768664698192391101,13964894845272601823,2157891750114516465,2098041621376222390,15254900592137854779,16992413385724384433,17835062792555470315,1432071325658101805,4845296021198331715,5675625272104043487,16109750660063617003,13857003370520857780,16099192492166041074,17608507052189143827,7394116679860469145,9536763814077262628,4144679241077897]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_15 : List (List Nat) := [[w34,w4,w1,w6,w0,w2,w3],[w34,w4,w1,w0,w2,w3],[w47,w4,w1,w6,w0,w2,w3],[w4,w1,w50,w6,w0,w2,w3],[w4,w1,w50,w0,w2,w3],[w4,w1,w6,w0,w2,w3,w65],[w84,w4,w1,w6,w0,w2,w3],[w41,w4,w1,w6,w0,w2,w3],[w41,w4,w1,w0,w2,w3],[w4,w1,w6,w13,w0,w2,w3],[w26,w4,w1,w6,w0,w2,w3],[w4,w1,w6,w0,w20,w2,w3],[w32,w4,w1,w6,w0,w2,w3],[w4,w370,w1,w0,w2,w3],[w206,w4,w1,w0,w2,w3],[w4,w1,w0,w2,w225,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_15 : LevelN true s16_T 7 s16_d_7_15 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 983 [15120912575832439475,2767376649268898993,13931286949180875387,6769849081606266353,17860137644253896517,1359941243356883981,723602756227706366,8457190988546852319,16102544033757133435,9393943351049827283,6771256458392488907,14667578976652091285,4252717784375528907,2314955900640567776,6770318166858944608,413171069783900357,109457679765987182,14685020185986195246,10224681852461244301,11802534249196639711,12258135245599763883,12052722744837405344,10055316097342503452,11864936319306135738,8457190988546585567,12224927325061463546,4229877833945736671,2512859826094258859,5070476374358669497,16116840855159300010,11699774334349047059,7340720428999682218,7340617424085532582,3123513225071909543,3119679205002163486,16090888552951504686,1980102504596133989,10516720127032252187,6314533028324499285,13978082281943850846,3947064374555979254,10763032825234633643,5565875279721147897,16076756201953178847,2065199019414960741,5893310979175310815,7089416303025764623,12352718072369784439,7340786432390532922,6534272121409764012,14557707638879412138,2512859821034343281,16116876039537866939,12297964847644768019,12079065276703345319,8493695773532990266,9349969212423167474,17397932758393038434,17960121753409240979,17960236550102913581,16119893770738033757,4465340883200242277,12311382057832210269,913411991682030677,13063627182980115724,384291812083579732,7288272688318342437,2512848252017227093,15769779465012503218,17348094204807888378,12469355297840113741,7448376425567875557,12338371023648536053,5034928398702342579,6771010168279096831,14186087507245312647,2921191449204776439,7662215645884738085,11666124438522438314,17558047147800569446,12152785450345298512,2497925879488324264,4089197431606867874,11136062823096594737,13958858526579119583,12144138254501961201,14368288666388225525,17472475252180848818,6187670314166661677,6771040259990019967,17997755371564162999,7532948111243797085,7451862509611722597,3325752341892030330,17858846163784610599,6509505100730918749,2461206604875720314,4768734147786093255,17407221183578871586,8227836684409479485,2460783848511276882,12703251229367738999,4477112658624006915,578718074951066080,7076807778209250917,1007315048557110822,17824670406524226508,9550257248205683515,14703684008010380121,2586943304574575078,3701383389476944190,13453284652712076774,4275241212696469090,17678069043256251573,6177898490170247261,112613539249765]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_16 : List (List Nat) := [[w4,w1,w86,w0,w2,w3],[w4,w155,w1,w0,w2,w3],[w4,w1,w0,w2,w110,w3],[w22,w4,w1,w13,w0,w2,w3],[w26,w22,w4,w1,w0,w2,w3],[w4,w1,w93,w0,w2,w3],[w4,w184,w1,w0,w2,w3],[w4,w1,w0,w104,w2,w3],[w25,w4,w1,w0,w20,w2,w3],[w32,w25,w4,w1,w0,w2,w3],[w4,w1,w13,w0,w27,w2,w3],[w4,w1,w0,w27,w2,w3],[w55,w4,w1,w13,w0,w2,w3],[w55,w4,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_16 : LevelN true s16_T 7 s16_d_7_16 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 972 [1007030303420702475,13381234106381831046,5442052544462565556,13380392278762953483,4120215946736576944,3013997947992884676,16089097434929514814,2526315278607904868,6422808316445578207,11036174180337092996,12703251229367722588,2162821276940389123,2639354598602572322,362548587607238178,14186057618239512366,16130548466532352014,13434764402266846341,3004105120020017337,16522391696056759614,3126588568031014385,17430343809898992926,17682633099903892557,2460487524127434129,17555332216092238374,5924588638806342320,11918330379913824418,12946503914841548936,6771878092989209402,17418467466367328120,2461963379109993805,7651169805824553402,11755055458417287720,12132127897341893547,1991192100581432826,2250129768104887775,9968267682037868962,12937584946941221512,13636330574334602737,16620084343206800155,4449802358359248689,4266240028168281915,17518550366665264043,12960249198072763181,17574850241912810298,5617144656318942525,13179337005672778117,5013367586791123441,13375275137744849048,4468890497786592001,40077062923223526,9259489181584859168,2162718340152550992,12724321633429223398,5901452376139878193,3665706574692005179,6133447379433241266,13750579643543018997,6040698557588959665,16092014944917120597,13054068288427289536,9646568040295346448,8455341623568851503,4229773357522388818,10799486528550544043,16099609966830771699,7320002448846125621,17831554292375822887,4231892052020345869,7383503558587014647,1203061951767190390,5940846686526599345,2462469084287568007,2860733490223682271,2161571549476431650,6769845592365148952,3687868837192732569,6531721020484965675,15339078382575828469,6770329253634973271,11270372785154553273,9574401139237844309,4681040499767041896,4806046547271611407,13385459020105692175,12876845310486986994,4680563890523421508,6057107581786403551,5373603154400455467,4485010551838995612,9574456222292501471,5064541107876611419,8673363092456827336,747034132375770524,7320686905222618916,6138709042562173316,4465431747917157855,15339087320399420206,16084638997433125000,3665736974862562433,12273815959211692725,10182064573204849631,11952363907946758629,337834866148177236,9250499738922627147,28528332154871808,396843433385285640,14284840638318205886,5787125889872294624,9293325026066986463,1650213774983413]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_17 : List (List Nat) := [[w4,w1,w13,w0,w2,w101,w3],[w49,w4,w1,w13,w0,w2,w3],[w49,w4,w1,w0,w2,w3],[w4,w221,w1,w0,w2,w3],[w54,w4,w1,w0,w2,w3],[w4,w1,w0,w129,w2,w3],[w4,w1,w46,w0,w2,w3],[w4,w177,w1,w0,w2,w3],[w4,w1,w0,w62,w2,w3],[w4,w1,w90,w0,w2,w3],[w4,w638,w1,w0,w2,w3],[w4,w1,w85,w0,w2,w3],[w4,w1,w0,w20,w2,w74,w3],[w4,w1,w0,w2,w74,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_17 : LevelN true s16_T 7 s16_d_7_17 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 856 [12805153877233402335,16091690304629840690,1975494694382992277,1969653370237345563,6611529561407627749,7531793539685321381,9821772112994447635,7531801462584974107,12805188580569219551,5617477877744656210,12262828674635224493,5416505625896215835,5618111196259447735,6348781769112689560,9808267577303086622,3130766709291661099,13550753722348547575,13194312831405830837,17671488655372677553,16076473421306250077,6276704315169405317,77881960880487189,2166251101078782431,6768945561758228968,670458964481534106,5409169575547659240,7184291052161118539,2606359190457676942,17372047162228909535,1289769038966138909,16086402568579134175,17650537077885762019,16073884174601689421,1491037899697560705,3665792855044305211,16098969120038989337,4465292977115676325,7055012257384328126,16074446731636900862,1423038385461534337,16081814071087968587,16120966871038958386,16420111313343892626,4962725231729106766,14286860372692691011,2601776498161439843,7532333383748335071,12132121017797544040,12775326415593007164,2166352436110904083,477626777465062632,7358463658323739136,5616005361921689704,1127973518370144449,2157609652139351548,12770884035232063992,14064162516119927572,512210498731540961,4129228020084236059,5282149636823183799,17417138673192661736,16076473013284333457,16728735612389588101,13898015243647442739,3799546832957160254,2190085054398180155,17009527017237065203,16087407484899506869,6770570870056633668,4799533123076743035,9107783232448337119,5405357814005651861,7277911224583349216,6173131000153899150,23958375118504064,10511179209023809109,12338525701730417329,16083232112248075083,16117032505087753778,18137648296866045888,8740914090053978973,5616200678878704102,888773066390001508,17678612423598494322,3128685293636102429,6130156704079244043,2186134047813883573,13577064160276343659,6155057469422220693,5040424232518445861,3671193661559977003,3128641663089717035,12952271023716365103,6103273919911511218,13924554973954517803,17612246581975662068,13212986645498148429,16072324470951340907,3196975690960748997,5938985826031868246,2579534861721]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_18 : List (List Nat) := [[w181,w4,w1,w0,w20,w2,w3],[w181,w4,w1,w0,w2,w3],[w4,w1,w0,w20,w2,w289,w3],[w33,w4,w1,w0,w20,w2,w3],[w33,w4,w1,w0,w2,w3],[w4,w362,w1,w0,w2,w3],[w105,w4,w1,w0,w2,w3],[w4,w1,w121,w0,w2,w3],[w4,w1,w44,w0,w2,w3],[w4,w136,w1,w0,w2,w3],[w4,w1,w63,w0,w2,w3],[w4,w1,w99,w0,w2,w3],[w4,w360,w1,w0,w2,w3],[w4,w1,w119,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_18 : LevelN true s16_T 7 s16_d_7_18 := levelStep_fast (nl := 1290) (nx := s16_x_6) (decHints s16_P 869 [16099168462140281099,7721459507956986821,6580520544148543624,8598874400351808336,6155107235578926773,12703252328879576427,5502818616434775379,6343320236214722688,17789306512058745376,8493595726777256269,6248380859736831676,12345129166697838261,16121779118662183763,7736161568566235507,6227104267552284523,6165980623894632310,12732388790458066984,6770805931319693586,9680123841960962940,13054643522207492130,4463316678858199730,6247026407318664487,6147894350351529813,5416505764786385850,6769090232249081739,6769037644434628524,9346840713869217996,10511280525327887141,10028294946610606775,3106123733672730411,16347992589958076703,1972363277641952193,13822918808464318235,11652331622282682198,13066533191640538907,4257222414795101873,16734854913674908849,15879112157896385057,16314076288528582114,4256431743497813635,13746638717585148689,14258193276692734899,16293282315858044015,4478233452238429829,16087599898021458408,2587386325093010963,16260560851564619806,2441315020962468786,15411086331377477694,16115132770942803443,3094322558897550242,9693485989210744862,16073661684631086638,6769952447191186321,5410143919687154525,16090941322615976673,16073978142026319522,13006182379732025891,17786367762922528587,4464308398416231773,13485056076434235287,15518833130408019266,1419019289731513275,15644924637619663179,6944550962591762401,1004338040067153392,16068984768475293819,17315929989293409762,6811577747711518557,1418997905575988465,2198285707358953803,15411244661223055114,16116652274385549836,17503443696194009331,1975498819399849053,16115711813706563807,9117702231085399909,940682434615561995,13022637425436867339,813758511262053296,2669397988733553563,4465287004185354018,6432639874056314690,6770686869801623029,9535631326747510286,12699629339665388937,5405639220279655171,600677034108896,9247400909558711814,16285026023068685696,6542258141974758739,11172193837096415714,12733006227897962719,4479305615976741299,6769725936004807093,18065976574253326142,16331780542304197165,6209942847103966289,11656815442079146437,123477]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := ((((s16_d_7_0 ++ s16_d_7_1) ++ (s16_d_7_2 ++ s16_d_7_3)) ++ ((s16_d_7_4 ++ s16_d_7_5) ++ (s16_d_7_6 ++ (s16_d_7_7 ++ s16_d_7_8)))) ++ (((s16_d_7_9 ++ s16_d_7_10) ++ (s16_d_7_11 ++ (s16_d_7_12 ++ s16_d_7_13))) ++ ((s16_d_7_14 ++ s16_d_7_15) ++ (s16_d_7_16 ++ (s16_d_7_17 ++ s16_d_7_18)))))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_0 s16_l_7_1) (LevelN_append s16_l_7_2 s16_l_7_3)) (LevelN_append (LevelN_append s16_l_7_4 s16_l_7_5) (LevelN_append s16_l_7_6 (LevelN_append s16_l_7_7 s16_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_9 s16_l_7_10) (LevelN_append s16_l_7_11 (LevelN_append s16_l_7_12 s16_l_7_13))) (LevelN_append (LevelN_append s16_l_7_14 s16_l_7_15) (LevelN_append s16_l_7_16 (LevelN_append s16_l_7_17 s16_l_7_18)))))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 304 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := [[w5,w1,w0,w2,w3],[w8,w1,w0,w2,w3],[w4,w9,w1,w0,w2,w3],[w4,w1,w0,w16,w2,w3],[w19,w4,w1,w0,w2,w3],[w17,w4,w1,w0,w2,w3],[w4,w10,w1,w0,w2,w3],[w4,w1,w0,w2,w36,w3],[w28,w4,w1,w0,w2,w3],[w14,w4,w1,w0,w2,w3],[w4,w30,w1,w0,w2,w3],[w4,w1,w0,w2,w3,w11],[w39,w4,w1,w0,w2,w3],[w7,w4,w1,w0,w2,w3],[w4,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelN true s16_T 8 s16_d_8_0 := levelStep_fast (nl := 304) (nx := s16_x_7) (decHints s16_P 994 [17574083888689122891,16115561855181729602,18185451685994164704,11509505887118835609,1657148620706670076,15704865206110977855,18347416645922397755,3094572517225967609,17532272512003142575,5112552885108810418,12692954809583990095,18841553438001923,13735703669359054320,7327456661384157957,16102321458029342566,17356905916739365889,17768661712984518626,823884196743636646,10015001743225458479,17791186032946801071,3566578188676691702,3345770863507714351,13135702372756207163,4508349153515904820,17729895934884230059,7070088121068048346,2440861262194405567,7791754167025016314,2159027860497620838,7003624344314306530,1006101201363973691,16583131197021087277,17596090540719464321,4399436296317063965,15050848559692710374,17321828429048339203,17736283725946482759,9180573818802267723,12742007917248753879,15201449996826505428,16078691036654597711,2158704023077593921,4746663713106804580,2237660222921498506,938139402140573914,17741920176690769758,1521651866725601191,4897356720768547711,5899440592407426294,13456539135705610234,13029159235260271363,6558596613555248900,5552364061029500336,2159316601304450480,12821906422056224485,17872559268583102495,13774962107013566232,17309849608853070379,17622342032506535717,17325874814788952027,16071978586914887453,862736169681138144,12842898022179998619,836274573173472036,17497879280770314139,6277454652012487355,17475969808047337679,12042047481956177693,17717790897590564751,12836299224218007325,16078478744830551220,2342398636150891728,2890732489211246670,15050748528534192607,6558842213301771013,5196576599879772912,16079682314443022082,10961190304767420289,12885329289288516063,17497807078875648723,15572869315353626653,17796006873847951919,17879204696776706333,10511196963437759757,2159073460575395716,2462051600411078009,16499306649290227245,17458236881299962655,16116445699253438749,18271630503714880401,17411443224908783436,12770891577903163933,16073377027560913668,16073368712442349264,16132726781832074960,7202848968855086241,17689286810521642703,5899440779424304981,11664191720006860545,15716991843976972427,6378601778128003551,3351207309826180593,5441395409265638273,9156927172133123256,16093646208423115003,9948238871321872785,2160266686650954207,6565670911282640955,2158043069782984808,5441388385464232059,9837780094519313592,9404229092584162950,17789669265747063263,14407045926076146010,14768121941150665968,10128517482435042552,5410147763588674910,9796886663652020011,17720809523379225055,2158563285563068229,4584935797623747932,11597227511311372060,1877748221670826225,17491918255027691768,7502418426267008803,10146478591900881375,17924853716082934239,13970034841944955933,6755926694665516379,15327671147132968813,17358797550889915318,17014024239481302836,2157454981448202095,17451234279921147677,14699326198017273738,10511252125318341087,13970127495461047548,15122890864816693798,2159613588999577077,16097591466461880205,3229608061976931025,3002847]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := [[w4,w1,w0,w2,w48,w3],[w22,w4,w1,w0,w2,w3],[w25,w4,w1,w0,w2,w3],[w4,w1,w13,w0,w2,w3],[w4,w1,w0,w2,w3,w60],[w26,w4,w1,w0,w2,w3],[w56,w4,w1,w0,w2,w3],[w4,w1,w0,w20,w2,w3],[w4,w1,w0,w2,w3,w106],[w32,w4,w1,w0,w2,w3],[w67,w4,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelN true s16_T 8 s16_d_8_1 := levelStep_fast (nl := 304) (nx := s16_x_7) (decHints s16_P 710 [16589587547780000243,4279745912101027361,2442828116499588278,18239001139554940446,18208580075995898335,7053308398810856477,2466607450751558111,2460007399175637835,15141913245639631327,4475999834702243430,9011132966863871755,4968170837801395723,7397999875334386402,18348191677439484991,2442677833088864172,7053311987205595615,16097663552682505787,7867339818876167905,14552131080303314534,3400752687140746155,12338371547541189164,10511158383357646582,13970105518113398013,16080632292906778217,17407241479770811105,17631939073261417874,1814690544781190802,16138928743866964271,9178021442248113377,10369008174453155576,5412755370311949815,6709788986644225880,2157490162214363615,5628926332675450399,15272085141364180582,2198285787942773217,17430702299416322998,10345295663477591896,4548058269160961566,5700983314260067302,5425579965339280102,17428799182184416440,9841201394225219717,4545933570026776616,16725829495439109662,14917925229855962865,13969935721375997426,7531810909610384891,13135703471999346718,17428761683867690595,17756270422659317353,16617453529643479954,9807099320092421937,9358265558394412641,9621912396764945915,9651642746950672216,3119608835403094111,6850579968736670011,6340542570182051864,17428859218353410143,17608897460977999356,6394258604746023659,18383119535740600799,2159002144143846902,9837418880683680461,2729731066155270882,12847401610407700542,18384220847317601059,16078387360946052915,16725844561341850114,9378220821253906209,13279853853039298018,207034212742563971,17908285602319992966,2769553354594067077,17761981359483420946,17503303852066299895,12546450415532629021,5425467813569373160,206921644616328370,2748922182093447720,2805945286787728095,2381015222549680305,9156695390430986558,2172292280554429943,2212649093]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := (s16_d_8_0 ++ s16_d_8_1)
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := (LevelN_append s16_l_8_0 s16_l_8_1)
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 26 = s16_d_8.length := rfl
def s16_d_9 : List (List Nat) := [[w4,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 26) (nx := s16_x_8) (decHints s16_P 31 [6794598090984664907,16203852477992661295,11095848808451388913,18203472704929397823,4546101661189095397,936075305727]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def s17_T : Nat := 12586096410034761968
def s17_R : List Nat := [0,1,2,3,4,5]
def s17_E : List (Nat × Nat × Nat) := [(0,48,49),(1,24,26),(2,0,4),(3,18,26),(4,10,26),(5,4,36)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,10,[0,5,3,4,2],false) := mkSlice (w := 2) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,10,[0,5,3,4,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,14,15,22,26,28,43,49,58,63],[0,11,17,30,33,35,36,41,48,62])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,16384,32768,4194304,67108864,268435456,8796093022208,562949953421312,288230376151711744,9223372036854775808]
def s17_QM : List Nat := [1,2048,131072,1073741824,8589934592,34359738368,68719476736,2199023255552,281474976710656,4611686018427387904]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 10 10 1024 (ofL [1127000493261825,1074791425]) (ofL [1152921504606846975,1099511627775]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_10 : List (List Nat) := [[w4,w1,w0,w2,w3,w639]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_10 : LevelN true s17_T 10 s17_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [212960]) s17_cfg (LevelN_nil true s17_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 11 := lowSearch s17_B s17_l_10 (by decide +kernel)

def T_raw : Nat := 12586096410034761968
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [11, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s17_T) (V := 13) (p0 := 4) (p1 := 36) (p2 := 46) (p3 := 62) (by decide +kernel) (by decide +kernel) s17_B (by change LowN true s17_R s17_T 11; exact s17_L) h hlt

end PEqualNP.Outside.V_meta_128489__k13

theorem PEqualNP.Outside.V_meta_128489__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586096410034761968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586096410034761968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128489__k13.upper, PEqualNP.Outside.V_meta_128489__k13.lower⟩
