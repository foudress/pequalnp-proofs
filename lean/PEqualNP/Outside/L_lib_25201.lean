import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25201
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig := if d = 0 then a &&& b else a ||| b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
theorem bin_comm (d : Nat) (a b : Sig) : bin d a b = bin d b a := by
  unfold bin; split <;> [exact BitVec.and_comm a b; exact BitVec.or_comm a b]
def LiveA (target : Sig) : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target} ∧ proper target
  | k + 1, t, S =>
    (∃ (u : Nat) (U : Finset Sig) (a : Sig), t = u + 1 ∧ S = insert a U ∧ proper a ∧
      neg a ∉ insert a U ∧ LiveA target k u (insert (neg a) U)) ∨
    (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧
      LiveA target k t (insert (bin d a b) U))
theorem LiveA.stop {target : Sig} (hp : proper target) : LiveA target 0 0 {target} := ⟨rfl, rfl, hp⟩
theorem LiveA.unary {target : Sig} {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
    (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)) :
    LiveA target (k + 1) (t + 1) (insert a U) :=
  Or.inl ⟨t, U, a, rfl, rfl, ha, hfresh, tail⟩
theorem LiveA.binary {target : Sig} {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)) :
    LiveA target (k + 1) t (insert a (insert b U)) :=
  Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem LiveA.ind {target : Sig} {motive : ∀ (k t : Nat) (S : Finset Sig), LiveA target k t S → Prop}
    (stop : ∀ (hp : proper target), motive 0 0 {target} (LiveA.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)),
      motive k t (insert (neg a) U) tail → motive (k + 1) (t + 1) (insert a U) (LiveA.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)),
      motive k t (insert (bin d a b) U) tail →
      motive (k + 1) t (insert a (insert b U)) (LiveA.binary hd ha hb hab hfresh tail))
    {k t : Nat} {S : Finset Sig} (h : LiveA target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary hd ha hb hab hf tail (ih tail)
private lemma liveA_proper {target k t S} (h : LiveA target k t S) : ∀ a ∈ S, proper a := by
  induction h using LiveA.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | unary ha hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma liveA_size {target k t S} (h : LiveA target k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.add_zero, Nat.zero_add, Nat.le_refl, and_self]
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) = (if d = 0 then bit i a && bit i b else bit i a || bit i b) := by
  unfold bin; split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin 0) one
  | .or => xs.foldr (bin 1) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def witnessA (w : List Sig) (z : Sig) : Prop :=
  (∃ a, a ∈ w ∧ proper a ∧ z = neg a) ∨
  (∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧ bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
private lemma bin_repA {w a b} (d : Nat) (hd : d < 2) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witnessA w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := bin_laws a
  obtain ⟨_, _, _, _, _, _, b7, b8, b9, b10⟩ := bin_laws b
  have hd01 : d = 0 ∨ d = 1 := by omega
  by_cases he : a = b
  · subst b; left; rcases hd01 with rfl | rfl
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; rcases hd01 with rfl | rfl
    · exact b7.symm ▸ rz
    · exact b8.symm ▸ hb
  · left; rcases hd01 with rfl | rfl
    · exact b9.symm ▸ hb
    · exact b10.symm ▸ ro
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; rcases hd01 with rfl | rfl
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
  · left; rcases hd01 with rfl | rfl
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
  exact Or.inr (Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩)
private lemma neg_repA {w a} (ha : represented w a) : represented w (neg a) ∨ witnessA w (neg a) := by
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · exact Or.inl (by rw [neg_laws.1]; exact Or.inr (fun h => h.2 rfl))
  · exact Or.inl (by rw [neg_laws.2]; exact Or.inr (fun h => h.1 rfl))
  · exact Or.inr (Or.inl ⟨a, ham, hap, rfl⟩)
private lemma get_repA (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
private lemma gate_repA (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witnessA w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Nat) (hd : d < 2) :
      represented w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) ∨
      witnessA w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) := by
    have unit (v : Sig) : bin d v (if d = 0 then one else zero) = v := by
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact (bin_laws v).1
      · exact (bin_laws v).2.1
    cases l with
    | nil =>
      left; have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact Or.inr (fun hp => hp.2 rfl)
      · exact Or.inr (fun hp => hp.1 rfl)
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_repA w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact bin_repA d hd (get_repA w i) (get_repA w j)
  rcases ho with rfl | rfl | rfl
  · exact prim 0 (by decide)
  · exact prim 1 (by decide)
  · cases l with
    | nil => exact Or.inl (by simp only [gv, List.map_nil, List.headD_nil, neg_laws.1]; exact Or.inr (fun hp => hp.2 rfl))
    | cons i _ => exact neg_repA (get_repA w i)
private lemma pull_gateA {target} {w : List Sig} {z : Sig} {k t S} (h : LiveA target k t S)
    (hz : represented w z ∨ witnessA w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ LiveA target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveA_proper h z hm
      rcases hz with hr | (⟨a, ha, pa, rfl⟩ | ⟨d, a, b, hd, ha, hb, pa, pb, hab, rfl⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (neg a)
        have ht : LiveA target k t (insert (neg a) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : neg a ∉ insert a U := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.unary pa hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; exact hu v hv⟩
      · let U := S.erase (bin d a b)
        have ht : LiveA target k t (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extractA {target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ LiveA target k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, Nat.zero_le _, LiveA.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_repA w g (legal g (List.mem_cons_self ..))
    obtain ⟨l, u, T, hl, hu, hT⟩ := pull_gateA ht rep hs
    exact ⟨l, u, T, by simp only [List.length_cons]; omega, hu, hT⟩
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some _ => rfl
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
      change bit i (bin 0 _ _) = (_ && _)
      rw [bit_bin]; simp only [ite_true]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (bin 1 _ _) = (_ || _)
      rw [bit_bin]; simp only [Nat.reduceEqDiff, ite_false]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil => change bit i (neg zero) = !false; rw [bit_neg, bit_zero]
    | cons _ _ => exact bit_neg _ _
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
def combine {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then fun r => a r && b r else fun r => a r || b r
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def AvailableA {R} (pool : List (Wire R)) (v : Wire R) : Prop := v ∈ pool ∨ Constant v
def supplyA {R} (pool xs : List (Wire R)) := ∀ a ∈ xs, AvailableA pool a
def ReachA {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c =>
    (∃ (bank : List (Wire R)) (a : Wire R), ReachA roots p bank ∧ AvailableA bank a ∧ c = inv a :: bank) ∨
    (∃ (d : Nat) (bank : List (Wire R)) (a b : Wire R), d < 2 ∧ ReachA roots p bank ∧
      AvailableA bank a ∧ AvailableA bank b ∧ c = combine d a b :: bank)
theorem ReachA.start {R} {roots : List (Wire R)} : ReachA roots 0 roots := rfl
theorem ReachA.one {R} {roots : List (Wire R)} {p bank a} (h : ReachA roots p bank)
    (ha : AvailableA bank a) : ReachA roots (p + 1) (inv a :: bank) :=
  Or.inl ⟨bank, a, h, ha, rfl⟩
theorem ReachA.two {R} {roots : List (Wire R)} {p bank a b} (d : Nat) (hd : d < 2) (h : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) : ReachA roots (p + 1) (combine d a b :: bank) :=
  Or.inr ⟨d, bank, a, b, hd, h, ha, hb, rfl⟩
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def RunA {R} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs =>
    (∃ (ka : Bool) (a : Wire R) (rest : List (Wire R)), (a :: rest).Perm zs ∧
      RunA goal s (inv a :: kept ka a rest)) ∨
    (∃ (d : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), d < 2 ∧ (a :: b :: rest).Perm zs ∧
      RunA goal s (combine d a b :: kept ka a (kept kb b rest)))
theorem RunA.stop {R} {goal : Wire R} : RunA goal 0 [goal] := List.Perm.refl _
theorem RunA.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : RunA goal s xs) : RunA goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    rcases h with ⟨ka, a, rest, q, h⟩ | ⟨d, ka, kb, a, b, rest, hd, q, h⟩
    · exact Or.inl ⟨ka, a, rest, q.trans p, h⟩
    · exact Or.inr ⟨d, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem RunA.one {R} {goal : Wire R} {s : Nat} {a : Wire R} {rest : List (Wire R)} (ka : Bool)
    (h : RunA goal s (inv a :: kept ka a rest)) : RunA goal (s + 1) (a :: rest) :=
  Or.inl ⟨ka, a, rest, List.Perm.refl _, h⟩
theorem RunA.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (d : Nat) (hd : d < 2) (ka kb : Bool)
    (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))) : RunA goal (s + 1) (a :: b :: rest) :=
  Or.inr ⟨d, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem RunA.ind {R} {goal : Wire R} {motive : ∀ s ws, RunA goal s ws → Prop}
    (stop : motive 0 [goal] RunA.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : RunA goal s xs), motive s xs h → motive s zs (RunA.perm p h))
    (one : ∀ {s a rest} (ka : Bool) (h : RunA goal s (inv a :: kept ka a rest)),
      motive s _ h → motive (s + 1) (a :: rest) (RunA.one ka h))
    (two : ∀ {s a b rest} (d : Nat) (hd : d < 2) (ka kb : Bool) (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (RunA.two d hd ka kb h))
    {s ws} (h : RunA goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h RunA.stop stop
  | succ s ih =>
    rcases h with ⟨ka, a, rest, p, h⟩ | ⟨d, ka, kb, a, b, rest, hd, p, h⟩
    · exact perm p (RunA.one ka h) (one ka h (ih h))
    · exact perm p (RunA.two d hd ka kb h) (two d hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem both_constant {R} {a b : Wire R} (d) (h : Constant a) (g : Constant b) : Constant (combine d a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; unfold combine; split <;> exact ⟨_, rfl⟩
theorem from_constant {R} (d) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : AvailableA bank a) (hb : AvailableA bank b) : AvailableA bank (combine d a b) := by
  unfold combine
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.false_and]⟩
    · simpa only [Bool.true_and] using hb
    · simpa only [Bool.false_or] using hb
    · exact Or.inr ⟨true, by funext x; simp only [Bool.true_or]⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.and_false]⟩
    · simpa only [Bool.and_true] using ha
    · simpa only [Bool.or_false] using ha
    · exact Or.inr ⟨true, by funext x; simp only [Bool.or_true]⟩
theorem availableA_cons {R} {bank v} (w : Wire R) (h : AvailableA bank v) : AvailableA (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id
theorem extend_oneA {R} (roots : List (Wire R)) {p bank a} (hp : ReachA roots p bank)
    (ha : AvailableA bank a) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (inv a) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a ≤ p + 1 + cost (inv a) := by
  classical
  by_cases c : Constant a
  · refine ⟨p, bank, hp, Or.inr (inv_constant c), fun _ h => h, ?_⟩
    simp only [cost, c, inv_constant c, ite_true]; omega
  · refine ⟨p + 1, _, ReachA.one hp ha, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, c, ite_false]; omega
theorem extend_twoA {R} (roots : List (Wire R)) {p bank a b} (d : Nat) (hd : d < 2) (hp : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (combine d a b) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine d a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant d c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant d ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ReachA.two d hd hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contractionA {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : RunA goal s ws) (roots : List (Wire R)) {p bank}
    (hp : ReachA roots p bank) (hs : supplyA bank ws) :
    ∃ q next, ReachA roots q next ∧ AvailableA next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using RunA.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supplyA bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @one s a rest ka _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_oneA roots hp (hs a (List.mem_cons_self ..))
    have ht : supplyA T (inv a :: kept ka a rest) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hh
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a rest ka
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons]
    omega
  | @two s a b rest d hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_twoA roots d hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supplyA T (combine d a b :: kept ka a (kept kb b rest)) := by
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
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = combine d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, combine]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase1 (a : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (U.erase a) else U.erase a) = U := by
  ext j; by_cases aa : a ∈ U
  · simp only [decide_eq_true aa, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2), fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨ha, hj⟩⟩
  · simp only [decide_eq_false aa, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun h => h.2, fun hj => ⟨fun ha => aa (ha ▸ hj), hj⟩⟩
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
theorem list_runA {T : Sig} {k t S} (h : LiveA T k t S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : RunA (observe T) k (v.map observe) := by
  classical
  induction h using LiveA.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact RunA.perm (eq.map _) RunA.stop
  | @unary k t U a ha fresh _ ih =>
    let rest := (U.erase a).toList
    let ka := decide (a ∈ U)
    let tail := kept ka a rest
    have er : rest.toFinset = U.erase a := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have nd := kept_nd ka a rest hr ar
    have ht : tail.toFinset = U := by
      change (kept ka a rest).toFinset = U
      rw [kept_fin, er]; exact kept_insert_erase1 a U
    have hf : neg a ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz))
    have progress := ih (neg a :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((neg a :: kept ka a rest).map observe) at progress
    rw [List.map_cons, map_kept, obs_neg] at progress
    have perm : (a :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ar, hr⟩) hv
      rw [List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2), fun h => h.elim Or.inl (fun hj => if ha' : j = a then Or.inl ha' else Or.inr ⟨ha', hj⟩)⟩
    exact RunA.perm (perm.map _) (RunA.one ka progress)
  | @binary k t U a b d hd ha hb hab fresh _ ih =>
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
      rw [kept_fin, kept_fin, er]; exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact RunA.perm (perm.map _) (RunA.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  apply bit_ext; intro r; rw [bit_table, bit_neg, bit_table]; rfl
theorem table_comb (d : Nat) (f g : Wire Row) : table (combine d f g) = bin d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_bin, bit_table, bit_table]; unfold combine; split_ifs <;> rfl
theorem availableA_rep {bank : List (Wire Row)} {a} (h : AvailableA bank a) : represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · right; intro hp
    cases b
    · exact hp.1 (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact hp.2 (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
theorem reachA_live_sub {roots : List (Wire Row)} {p bank}
    (h : ReachA roots p bank) {T k t S} (run : LiveA T k t S) (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l u V, l ≤ p + k ∧ LiveA T l u V ∧ ∀ a ∈ V, a ∈ roots.map table := by
  induction p generalizing bank k t S with
  | zero => obtain rfl := h; exact ⟨k, t, S, by omega, run, sub⟩
  | succ p ih =>
    rcases h with ⟨bank', a, hr, ha, rfl⟩ | ⟨d, bank', a, b, hd, hr, ha, hb, rfl⟩
    · rw [List.map_cons, table_inv] at sub
      have rep := neg_repA (availableA_rep ha)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
    · rw [List.map_cons, table_comb] at sub
      have rep := bin_repA d hd (availableA_rep ha) (availableA_rep hb)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
theorem reachA_live {roots : List Sig} {p bank T} (hp : proper T)
    (h : ReachA (roots.map observe) p bank) (hit : AvailableA bank (observe T)) :
    ∃ k t S, k ≤ p ∧ LiveA T k t S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := availableA_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, u, V, hl, hr, hs⟩ := reachA_live_sub h (LiveA.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, u, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e] at hs; exact hs
theorem liveA_row_diff {T k t S} (h : LiveA T k t S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @unary k t U a ha hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a, Finset.mem_insert_self .., fun aeq => hd (by rw [bit_neg, bit_neg, aeq])⟩
    · exact ⟨v, Finset.mem_insert_of_mem hu, hd⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd'⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), fun beq => hd' (by rw [bit_bin, bit_bin, aeq, beq])⟩
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd'⟩
theorem raw_requiredA {T k t S} (h : LiveA T k t S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := liveA_row_diff h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_diffA {T k t S} (h : LiveA T k t S) (ht0 : t = 0) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | unary _ _ _ _ => omega
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih ht0
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def LowerA (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (observe T) → L ≤ p
def ImpossibleA (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k t, k ≤ cap → ¬LiveA T k t S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossibleA {roots T L} (hp : proper T) (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : ImpossibleA T L roots.toFinset) : LowerA roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, t, S, hk, run, hs⟩ := reachA_live hp h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_requiredA run roots a hs r s hd iso
  by_contra! small
  exact noRun k t (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  cases b
  · exact hv.1 (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
  · exact hv.2 (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0; rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nbA (o a b : Nat) : Nat := bif Nat.beq o 0 then Nat.land a b else Nat.lor a b
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := fun hz => by
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nbA (o a b : Nat) : W (nbA o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  · unfold nbA; rw [nbeq h0]; simp only [Bool.cond_false, h0, ite_false]; exact tb_lor a b _
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_not (a : Nat) : W (Nat.xor full a) = neg (W a) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hf : full.testBit r.val = true := by revert r; decide +kernel
  rw [hf]; cases a.testBit r.val <;> rfl
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowNA (R : List Nat) (T L : Nat) : Prop := LowerA (rootsW R) (W T) L
def baseOKA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BasePA (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ (rootsW R).Nodup ∧ (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOKA_ok {T R E} (h : baseOKA T R E = true) : BasePA T R := by
  simp only [baseOKA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hT, hE⟩, hne⟩, nd⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; rw [bit_W, bit_W]
      have := h4 j hj; simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, nd, ess, ?_⟩
  cases R with
  | nil => exact False.elim (Bool.noConfusion hne)
  | cons i R =>
    obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
    exact ⟨fun hh => by rw [hh, bit_zero, bit_zero] at hd; exact hd rfl,
           fun hh => by rw [hh, bit_one, bit_one] at hd; exact hd rfl⟩
theorem lowOfA {T R E K} (hB : baseOKA T R E = true) (h : ImpossibleA (W T) K (rootsW R).toFinset) :
    LowNA R T (K + 1) := by
  have b := baseOKA_ok hB; exact lower_impossibleA b.2.2.2 b.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childOne (ws : List Sig) (a : Sig) (ka : Bool) : List Sig :=
  neg a :: kept ka a (ws.erase a)
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_stepA {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (oneStep : ws.length ≤ cap → ∀ a ∈ ws, ∀ ka, neg a ∉ ws → proper (neg a) →
      (childOne ws a ka).length ≤ cap → ImpossibleA T (cap - 1) (childOne ws a ka).toFinset)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      ImpossibleA T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    ImpossibleA T cap ws.toFinset := by
  classical
  intro k t hk h
  generalize he : ws.toFinset = S at h
  induction h using LiveA.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @unary k t U a ha hf tail _ =>
    have hsz := liveA_size (LiveA.unary ha hf tail)
    have hlen_ws : ws.length ≤ cap := by rw [← List.toFinset_card_of_nodup hn, he]; omega
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have fresh : neg a ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let rest := ws.erase a
    have er : rest.toFinset = ws.toFinset.erase a := erase_fin hn a
    have her : (insert a U).erase a = U.erase a := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨haj, hj⟩ => ⟨haj, hj.elim (fun h => absurd h haj) id⟩, fun ⟨haj, hj⟩ => ⟨haj, Or.inr hj⟩⟩
    have ke : (kept ka a rest).toFinset = U := by rw [kept_fin, er, he, her]; exact kept_insert_erase1 a U
    have rn : rest.Nodup := hn.erase _
    have ar : a ∉ rest := hn.not_mem_erase
    have nd : (childOne ws a ka).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)), kept_nd ka a _ rn ar⟩
    have eq : (childOne ws a ka).toFinset = insert (neg a) U := by change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childOne ws a ka).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact oneStep hlen_ws a am ka fresh hz len k t (by omega) (eq.symm ▸ tail)
  | @binary k t U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by rw [kept_fin, kept_fin, er, he, her]; exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h))), kept_nd ka a _ nk ax⟩
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k t (by omega) (eq.symm ▸ tail)
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidOneW (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig := W z :: kept ka (W a) (rest.map W)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidOneRaw (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat := z :: (bif ka then a :: rest else rest)
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidOneRaw_fin (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneRaw rest a z ka).map W).toFinset = (kidOneW rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidOneRaw_len (rest : List Nat) (a z : Nat) (ka : Bool) :
    (kidOneRaw rest a z ka).length = (kidOneW rest a z ka).length := by
  cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidOneRaw_nd {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (kidOneW rest a z ka).Nodup) :
    ((kidOneRaw rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidOneRaw rest a z ka).map W).toFinset.card = (kidOneW rest a z ka).length := by rw [kidOneRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidOneRaw_len]
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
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
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1; exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1.trans (i2 y (List.mem_cons_self ..)); exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelNA (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ImpossibleA (W T) k (s.map W).toFinset
theorem LevelNA_nil (T k) : LevelNA T k [] := fun _ h => by cases h
theorem LevelNA_append {T k D1 D2} (h1 : LevelNA T k D1) (h2 : LevelNA T k D2) : LevelNA T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h; exact h1 st h; exact h2 st h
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
theorem lowSearchA {R T E K W'} (hB : baseOKA T R E = true) (hI : LevelNA T K W')
    (h : W'.contains (R.map xN) = true) : LowNA R T (K + 1) := by
  apply lowOfA hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_inv {R S : Type} (rows : S → R) (a : Wire R) : restrictRows rows (inv a) = inv (restrictRows rows a) := rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (combine d a b) = combine d (restrictRows rows a) (restrictRows rows b) := by unfold combine; split_ifs <;> rfl
theorem restrict_runA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws) :
    RunA (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using RunA.ind with
  | stop => exact RunA.stop
  | perm p _ ih => exact RunA.perm (p.map _) ih
  | one ka _ ih => simp only [List.map_cons, restrict_kept, restrict_inv] at ih ⊢; exact RunA.one ka ih
  | two d hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact RunA.two d hd ka kb ih
theorem projected_boundA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : ReachA roots p bank) (hs : supplyA bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, ReachA roots q bs → AvailableA bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contractionA nc (restrict_runA rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceDA := Nat × Nat × List Nat
def SlicePropA (R : List Nat) (T : Nat) (s : SliceDA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, AvailableA (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2, v ∈ R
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
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) : rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs; exact Nat.pow_lt_pow_right (by omega) hv6; decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) : (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) : (rowOf vs w r).testBit vs[j] = r.testBit j := by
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
        intro x hx; have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChkA (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && (tbF T q == tbF G r))
theorem mkSliceA {R T E R' E' G d L vs w} (_hB : baseOKA T R E = true) (hB' : baseOKA G R' E' = true)
    (hL : LowNA R' G L) (h : sliceChkA R T R' G d vs w = true) : SlicePropA R T (d, L, vs) := by
  have b' := baseOKA_ok hB'
  simp only [sliceChkA, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw64, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, AvailableA ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r; change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r; change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]; exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr ⟨w.testBit i, e⟩
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]; exact (hr r.val r.isLt).2
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · rw [obs]; exact observe_proper b'.2.2.2
  · rw [obs]; exact hL
def cn (d v : Nat) : Nat := let m := Nat.land v d; bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def nbPoolA (d o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else Nat.xor d a
def mkPoolA (d : Nat) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPoolA d (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PSA (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, AvailableA bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply, tb_land, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply, tb_xor, h, Bool.true_xor]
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
def avDA (P : List Nat) (m : Nat) : Bool := P.any (fun x => Nat.beq x m)
theorem avDA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avDA P (Nat.land v d)) = true) :
    AvailableA bank (RF f v) := by
  simp only [avDA, Bool.or_eq_true, List.any_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr ⟨false, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr ⟨true, rfl⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
theorem pay_nbPoolA {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots bank p P} (o a b : Nat)
    (hr : ReachA roots p bank) (hP : PSA f bank P) (ha : AvailableA bank (RF f a)) (hb : AvailableA bank (RF f b)) :
    ∃ next, ReachA roots (p + 1) next ∧ PSA f next P ∧ AvailableA next (RF f (nbPoolA d o a b)) ∧ ∀ v, AvailableA bank v → AvailableA next v := by
  by_cases h0 : o = 0
  · subst h0; unfold nbPoolA; simp only [Nat.beq_refl, Bool.cond_true]
    have hn : RF f (Nat.land a b) = combine 0 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_land, combine, ite_true]
    refine ⟨_, ReachA.two 0 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
    rw [hn]; exact Or.inl (List.mem_cons_self ..)
  · by_cases h1 : o = 1
    · subst h1; unfold nbPoolA; rw [show Nat.beq 1 0 = false from rfl, Nat.beq_refl]; simp only [Bool.cond_false, Bool.cond_true]
      have hn : RF f (Nat.lor a b) = combine 1 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_lor, combine, show (1 : Nat) ≠ 0 by decide, ite_false]
      refine ⟨_, ReachA.two 1 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [hn]; exact Or.inl (List.mem_cons_self ..)
    · unfold nbPoolA; rw [nbeq h0, nbeq h1]; simp only [Bool.cond_false]
      refine ⟨_, ReachA.one hr ha, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [rf_xor dom]; exact Or.inl (List.mem_cons_self ..)
theorem getD_psA {f : Row → Row} {bank P} (hP : PSA f bank P) (i : Nat) : AvailableA bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr ⟨false, rf_zero⟩
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPoolA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots} (cs : List (Nat × Nat × Nat))
    {bank p P} (hr : ReachA roots p bank) (hP : PSA f bank P) :
    ∃ next, ReachA roots (p + cs.length) next ∧ PSA f next (mkPoolA d P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    obtain ⟨next, h1, h2, h3, _⟩ := pay_nbPoolA dom c.1 _ _ hr hP (getD_psA hP c.2.1) (getD_psA hP c.2.2)
    have hP' : PSA f next (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv; exact h2 v hv; rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨out, o1, o2⟩ := ih h1 hP'
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutRestA (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRestA d P vs (Nat.add acc 1)
    else if avDA P m then cutRestA d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEvalBinA (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avDA c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && (cb || avDA c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
def cutEvalNotA (k : Nat) (rest : List Nat) (a z : Nat) (ka : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (bif ka && ca then 1 else 0))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cutRestA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRestA d P l acc = some s0 →
      (∀ v ∈ l, AvailableA bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by simp only [cutRestA, Option.some.injEq] at h; exact ⟨(fun _ hv => by cases hv), by simp only [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRestA at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avDA P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [ha, Bool.or_true]); exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [hc, Bool.true_or]); exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]; simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢; omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with | nil => exact Nat.le_refl 0 | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka; simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kidOne_map (f : Row → Row) (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneW rest a z ka).map observe).map (restrictRows f) = RF f z :: kept ka (RF f a) (rest.map (RF f)) := by
  cases ka <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutPA (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ ReachA (roots.map observe) c.2.2.1 bank ∧ PSA f bank c.2.2.2 ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cutBin_sound {R T c k rest a b o ka kb} (hc : CutPA R T c) (ho : o < 2)
    (nd : (kidW rest a b (nbA o a b) ka kb).Nodup)
    (h : cutEvalBinA k rest a b (nbA o a b) ka kb c = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalBinA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1; set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nbA o a b) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avDA c.2.2.2 mb) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avDA c.2.2.2 mb); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (kb && !(cb || avDA c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nbA o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (nbA o a b)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        have hnb : RF f (nbA o a b) = combine o (RF f a) (RF f b) := by unfold RF; rw [W_nbA, obs_bin, restrict_comb]
        refine ⟨_, combine o (RF f a) (RF f b) :: bank, ReachA.two o ho hr (avDA_ok dom hP ha') (avDA_ok dom hP hb'),
          fun v hv => availableA_cons _ (hP v hv), hnb ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidW rest a b (nbA o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), AvailableA bank' v := fun v hv => by
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hkb rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka; exact kb' v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); exact kb' v hv
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nbA o a b)
    omega
theorem cutNot_sound {R T c k rest a ka} (hc : CutPA R T c)
    (nd : (kidOneW rest a (Nat.xor full a) ka).Nodup)
    (h : cutEvalNotA k rest a (Nat.xor full a) ka c = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ka).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalNotA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mz := Nat.land (Nat.xor full a) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + (bif ka && ca then 1 else 0)) =
        (sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (Nat.xor full a) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      rw [← hs0, e1, e2]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (Nat.xor full a)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨ha', hlt⟩ := h
        have hnot : RF f (Nat.xor full a) = inv (RF f a) := by unfold RF; rw [W_not, obs_neg, restrict_inv]
        refine ⟨_, inv (RF f a) :: bank, ReachA.one hr (avDA_ok dom hP ha'),
          fun v hv => availableA_cons _ (hP v hv), hnot ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidOneW rest a (Nat.xor full a) ka).map observe).map (restrictRows f)) := by
      rw [kidOne_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      cases ka
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kidOne_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (Nat.xor full a)
    omega
def mkCutA (Z : List SliceDA) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [])
  (s.1, s.2.1, c.2.length, mkPoolA s.1 (initPool s.1 s.2.2) c.2)
theorem cutsGoodA {R T} {Z : List SliceDA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SlicePropA R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCutA Z), CutPA R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, []) ∈ Z := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PSA f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [])).1 (Z.getD q.1 (0, 0, [])).2.2) := fun v hv' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'; rw [rf_land dom]; exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPoolA_ok dom q.2 (ReachA.start (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCutA, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_neg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_neg]
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := fun a b h => by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h; change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b; rw [bit_rename, bit_rename, hr] at he; exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem liveA_rename {T k t S} (h : LiveA T k t S) (f : Row → Row) (onto : Function.Surjective f) :
    LiveA (rename f T) k t (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) := ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.image_singleton]; exact LiveA.stop (pp _ hp)
  | @unary k t U a ha hf _ ih =>
    have fresh : rename f (neg a) ∉ (insert a U).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_neg] at fresh ih ⊢
    exact LiveA.unary (pp _ ha) fresh ih
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact LiveA.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) = (Nat.land v (loM i)).testBit (shM i + r.val) := Nat.testBit_shiftRight (Nat.land v (loM i))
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
    apply bit_ext; intro r; have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'; exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_soundA {T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : ImpossibleA (W T) k ((s.map (permN l)).map W).toFinset) : ImpossibleA (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : ImpossibleA (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      ImpossibleA (W T) k (s.map W).toFinset := by
    intro l; induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : ImpossibleA (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' t' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := liveA_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' t' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s; rw [Nat.eq_of_beq_eq_true hT.2]; exact h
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
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb; exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x := Nat.mod_two_eq_zero_or_one x; have hmod_y := Nat.mod_two_eq_zero_or_one y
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
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide); omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0 <;> first | omega | exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2; have hd2 := Nat.div_add_mod (x + y) 2; omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0; rw [h1] at hadd; omega
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K; have hpos : 0 < 2 ^ K := Nat.two_pow_pos K; omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := Nat.eq_of_testBit_eq fun i => by
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  have he := and_sub_eq_xor v (2 ^ K - 1)
  change (2 ^ K - 1 - v).testBit i = _
  conv_lhs => rw [← allM_land_eq hv, show Nat.land (2 ^ K - 1) v = v &&& (2 ^ K - 1) from Nat.land_comm _ _]
  rw [he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases v.testBit i <;> rfl
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := Nat.eq_of_testBit_eq fun idx => by
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]; cases hb : m.testBit idx; exact False.elim (h ⟨idx, hlt, hb⟩); rfl
    · simp only [hlt, decide_false]; exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, _, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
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
  | 0, _, _, _, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]; rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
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
        cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft]
        simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]; change (2 ^ N - 1).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt; refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft, Nat.succ_mul]
      rw [decide_eq_true (by omega : i' * N + N + j ≥ N), Bool.true_and, show i' * N + N + j - N = i' * N + j by omega]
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
      rw [h2, Bool.or_false]; cases w.testBit q <;> rfl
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
theorem killMaskU_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' _ run
  obtain ⟨v, hv, hne'⟩ := liveA_row_diff run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  apply hne'; rw [bit_W, bit_W]; exact hcov i j hi hj x hx (eidx.symm ▸ htb)
theorem killMaskM_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (nd : (l.map W).Nodup) (htight : l.length = k + 1)
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' hk run
  have hsz := (liveA_size run).2
  rw [List.toFinset_card_of_nodup nd, List.length_map, htight] at hsz
  have ht0 : t' = 0 := by omega
  obtain ⟨v, hv, hvp, hvq⟩ := mono_row_diffA run ht0 (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hvp hvq
  have hwx := hcov i j hi hj x hx (eidx.symm ▸ htb)
  simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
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
      · rcases ih hb hx with h | h; rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..); exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h; exact Or.inr (List.mem_cons_self ..); exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h; cases h; exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with | some blk => nth blk (Nat.mod i 16) | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev TabsA := List CutV × List (List Nat) × List Nat × List Nat
def TabsA.cuts (t : TabsA) : List CutV := t.1
def TabsA.perms (t : TabsA) : List (List Nat) := t.2.1
def TabsA.mts (t : TabsA) : List Nat := t.2.2.1
def TabsA.xts (t : TabsA) : List Nat := t.2.2.2
def hintOKBinA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalBinA k rest a b z ka kb c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def hintOKNotA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a z : Nat) (ka : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalNotA k rest a z ka c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidOneRaw rest a z ka
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
-- Each wire info entry: (w, uw, vw, vwM, kwU, kwM)
abbrev WIA := Nat × Nat × Nat × Nat × Nat × Nat
def suffOrA : List WIA → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, _, ku, km) :: ws => match suffOrA ws with
    | [] => [(ku, km)]
    | (su, sm) :: sfs => (Nat.lor ku su, Nat.lor km sm) :: (su, sm) :: sfs
def chkBrBinA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlen (Nat.add (bl ka) (bl kb))
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
def chkOpKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let mU0 := Nat.lor kRestU kzU
  let mM0 := Nat.lor kRestM kzM
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false false mU0 mM0 hs3
def pairKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let z0 := Nat.land a b
  match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
    else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z0 kaU kaM kbU kbM kRestU kRestM
      (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => none
  | some hs1 =>
  let z1 := Nat.lor a b
  if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
  else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z1 kaU kaM kbU kbM kRestU kRestM
    (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) (Nat.land (Nat.lor ua ub) (Nat.land vaM vbM)) prefWs bsWs hs1
def goBKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM : Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, vbM, kbU, kbM) :: bs, _ :: bsWs, _ :: sfs, prefU, prefM, hs =>
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    match pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM b ub vb vbM kbU kbM (Nat.lor prefU sfU) (Nat.lor prefM sfM) prefWs bsWs hs with
    | none => none
    | some hs' => goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefU kbU) (Nat.lor prefM kbM) hs'
  | _, _, _, _, _, hs => some hs
def goAKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, vaM, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    match goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs as asWs sfs prefU prefM hs with
    | none => none
    | some hs' => goAKA allM T k rlen n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def chkBrNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a z : Nat) (ka : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlenU (bl ka)
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
def goNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, _, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    let z := Nat.xor full a
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    let kRestU := Nat.lor prefU sfU
    let kRestM := Nat.lor prefM sfM
    match (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
      else
        let kzU := kaU
        let kzM := Nat.land (Nat.sub allM ua) va
        let mU0 := Nat.lor kRestU kzU
        let mM0 := Nat.lor kRestM kzM
        match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z true (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs with
        | none => none
        | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z false mU0 mM0 hs1) with
    | none => none
    | some hs' => goNotA allM T k rlenU n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def mkWIA (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : WIA :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vwM := Nat.sub allM vw
  (w, uw, vw, vwM, Nat.xor uw vw, Nat.land uw vwM)
def stOKA (T : Nat) (k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWIA blkM pow2N repM allM PM QM)
    let sfs := suffOrA winfo
    match goAKA allM T k (s.length - 2) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs with
    | none => none
    | some hs1 =>
      if Nat.blt (Nat.add k 1) s.length then some hs1
      else goNotA allM T k (s.length - 1) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs1
def levelLoopA (T k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOKA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx s hs with
    | none => false
    | some hs' => levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx ss hs'
abbrev TabsPA (R : List Nat) (T : Nat) (t : TabsA) : Prop :=
  (∀ c ∈ t.cuts, CutPA R T c) ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOKA (T : Nat) (t : TabsA) : Bool :=
  t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsPA {R T t} (hc : ∀ c ∈ t.cuts, CutPA R T c) (h : tabsRestOKA T t = true) : TabsPA R T t := by
  simp only [tabsRestOKA, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1, h.1.2, h.2⟩
theorem nodup_map_permN (l : List Nat) (hl : ∀ j ∈ l, j < 5) (xs : List Nat) (h : (xs.map W).Nodup) :
    ((xs.map (permN l)).map W).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, ⟨z, hz, eq1⟩, eq2⟩ => h.1 ⟨z, hz, permN_inj l hl (eq1 ▸ eq2)⟩, ih h.2⟩
theorem hintBin_soundA {R T t k next o rest a b ja jb i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (ho : o < 2) (nk : (kidW rest a b (nbA o a b) ja jb).Nodup)
    (hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a b (nbA o a b) ja jb i = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ja jb).toFinset := by
  unfold hintOKBinA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidRaw rest a b (nbA o a b) ja jb, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidRaw rest a b (nbA o a b) ja jb).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidRaw_nd nk)
        have hcard : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutBin_sound (ht.1 c (get16_mem hc1)) ho nk hi
theorem hintNot_soundA {R T t k next rest a ja i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (nk : (kidOneW rest a (Nat.xor full a) ja).Nodup)
    (hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a (Nat.xor full a) ja i = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ja).toFinset := by
  unfold hintOKNotA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidOneRaw rest a (Nat.xor full a) ja, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidOneRaw rest a (Nat.xor full a) ja).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidOneRaw_nd nk)
        have hcard : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidOneRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutNot_sound (ht.1 c (get16_mem hc1)) nk hi
def WInvA (P Q : List Nat) (x : WIA) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = x.1.testBit Q[j] ∧
    x.2.2.2.1.testBit (i * Q.length + j) = !(x.1.testBit Q[j]) ∧
    x.2.2.2.2.1.testBit (i * Q.length + j) = (x.1.testBit P[i] != x.1.testBit Q[j]) ∧
    x.2.2.2.2.2.testBit (i * Q.length + j) = (x.1.testBit P[i] && !(x.1.testBit Q[j]))
def KMaskCovA (P Q : List Nat) (mU mM : Nat) (l : List Nat) : Prop :=
  mU < 2 ^ (P.length * Q.length) ∧ mM < 2 ^ (P.length * Q.length) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mU.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mM.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true)
theorem kmCovA_zero (P Q : List Nat) : KMaskCovA P Q 0 0 [] :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, (fun _ _ _ _ _ hw => by cases hw), (fun _ _ _ _ _ hw => by cases hw)⟩
theorem kmCovA_lor {P Q u1 m1 u2 m2 l1 l2} (h1 : KMaskCovA P Q u1 m1 l1) (h2 : KMaskCovA P Q u2 m2 l2) :
    KMaskCovA P Q (Nat.lor u1 u2) (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, Nat.or_lt_two_pow h1.2.1 h2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.1 i j hi hj w hw hm.1; exact h2.2.2.1 i j hi hj w hw hm.2
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.2 i j hi hj w hw hm.1; exact h2.2.2.2 i j hi hj w hw hm.2
theorem kmCovA_single {P Q x} (hx : WInvA P Q x) : KMaskCovA P Q x.2.2.2.2.1 x.2.2.2.2.2 [x.1] := by
  refine ⟨hx.2.2.2.1, hx.2.2.2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.1; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.2; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
theorem wInvA_mk (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    WInvA P Q (mkWIA (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) (mkRep Q.length P.length)
      (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) w) := by
  unfold mkWIA; dsimp only
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vwM := Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hvwM : vwM < 2 ^ (M * N) := sub_allM_lt
  refine ⟨huw, hvw, hvwM, Nat.xor_lt_two_pow huw hvw, Nat.and_lt_two_pow _ hvwM, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by rw [mul_mkRep_tb N M _ (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt : i * N + j < M * N := calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
    _ = (i + 1) * N := by rw [Nat.succ_mul]
    _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etvM : vwM.testBit (i * N + j) = !(w.testBit Q[j]) := by change (Nat.sub (2 ^ (M * N) - 1) vw).testBit (i * N + j) = _; rw [sub_allM_tb hvw hlt, etv]
  refine ⟨etu, etv, etvM, ?_, ?_⟩
  · rw [tb_xor, etu, etv]
  · rw [tb_land, etu, etvM]
theorem suffOrA_ok (P Q : List Nat) : ∀ (ws : List WIA), (∀ x ∈ ws, WInvA P Q x) →
    KMaskCovA P Q ((suffOrA ws).headD (0, 0)).1 ((suffOrA ws).headD (0, 0)).2 (ws.map Prod.fst)
  | [], _ => kmCovA_zero P Q
  | x :: xs, hxs => by
    have ih := suffOrA_ok P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCovA_single (hxs x (List.mem_cons_self ..))
    unfold suffOrA
    cases hs : suffOrA xs with
    | nil =>
      rw [hs] at ih; simp only [List.headD_nil] at ih ⊢
      have hl1 : Nat.lor x.2.2.2.2.1 0 = x.2.2.2.2.1 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      have hl2 : Nat.lor x.2.2.2.2.2 0 = x.2.2.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hl1, ← hl2, ← List.singleton_append]
      exact kmCovA_lor hx ih
    | cons sf tl =>
      rw [hs] at ih; simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCovA_lor hx ih
theorem kzA_cov {P Q : List Nat} {z kzU kzM : Nat}
    (hu : kzU < 2 ^ (P.length * Q.length)) (hm : kzM < 2 ^ (P.length * Q.length))
    (hb : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kzU.testBit (i * Q.length + j) = (z.testBit P[i] != z.testBit Q[j]) ∧
      kzM.testBit (i * Q.length + j) = (z.testBit P[i] && !(z.testBit Q[j]))) :
    KMaskCovA P Q kzU kzM [z] := by
  refine ⟨hu, hm, fun i j hi hj w hw h0 => ?_, fun i j hi hj w hw h0 => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).1; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).2; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem kidOneW_append_fin (rest : List Nat) (a z : Nat) (ja : Bool) :
    ((rest ++ z :: kept ja a []).map W).toFinset = (kidOneW rest a z ja).toFinset := by
  ext v; cases ja <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_assoc]
theorem impossibleA_zero_ne {T z : Nat} (hT : T < 2 ^ 64) (hz : z < 2 ^ 64) (hne : z ≠ T) :
    ImpossibleA (W T) 0 ([W z]).toFinset := by
  intro k t hk run
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨_, hset, _⟩ := run
  have hmem : W z ∈ ({W T} : Finset Sig) := hset ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  exact hne (W_inj hz hT (Finset.mem_singleton.mp hmem))
theorem chkBrBinA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (hz_lt : nbA o a b < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ho : o < 2) (nk : (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).Nodup)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset)
    (hbr : chkBrBinA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a b (nbA o a b) ja jb mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  unfold chkBrBinA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb)))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hintBin_soundA ht hn ho nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidRaw (prefWs ++ bsWs) a b (nbA o a b) ja jb).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> cases jb <;> simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidRaw_fin]
      refine killMaskM_sound (kidRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hintBin_soundA ht hn ho nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + (bl ja + bl jb) = 0 := by
          have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (nbA o a b) T0
        · have hne : nbA o a b ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hjb : jb = false := by cases jb; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja hjb; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem chkOpKillA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat} {prefWs bsWs hs hs' : List Nat}
    (hT0 : T0 < 2 ^ 64) (ht : TabsPA R T0 t) (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k) (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nbA o a b) ∉ s.map W)
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hka : KMaskCovA t.mts t.xts kaU kaM [a]) (hkb : KMaskCovA t.mts t.xts kbU kbM [b])
    (hkz : KMaskCovA t.mts t.xts kzU kzM [nbA o a b])
    (hchk : chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      a b (nbA o a b) kaU kaM kbU kbM kRestU kRestM kzU kzM prefWs bsWs hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  set z := nbA o a b
  have hz_lt : z < 2 ^ 64 := by
    dsimp only [z, nbA]; cases Nat.beq o 0
    · exact Nat.or_lt_two_pow ha_lt hb_lt
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha_lt
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by cases jb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨fun hm => hfresh ((hperm.map W).mem_iff.mp ?_), kept_nd ja _ _ n1 n2⟩
    rcases mem_kept hm with h | h; rw [h]; exact List.mem_cons_self ..
    rcases mem_kept h with h | h; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  unfold chkOpKillA at hchk; dsimp only at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1; set n0 := t.cuts.length; set nl := next.length
  set cuts := toC16 t.cuts; set nx := toC16 next
  set mU0 := Nat.lor kRestU kzU; set mM0 := Nat.lor kRestM kzM
  cases h1 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (kmCovA_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKillA_ok {R : List Nat} {T : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM o : Nat} {ja jb : Bool} {prefWs bsWs hs hs_out : List Nat}
    (hT : T < 2 ^ 64) (ht : TabsPA R T t) (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInvA t.mts t.xts (a, ua, va, vaM, kaU, kaM)) (hb : WInvA t.mts t.xts (b, ub, vb, vbM, kbU, kbM))
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hfresh : W (nbA o a b) ∉ s.map W) (hnot0 : W (nbA o a b) ≠ zero) (hnot1 : W (nbA o a b) ≠ one)
    (hpk : pairKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      s a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM prefWs bsWs hs = some hs_out) :
    ImpossibleA (W T) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kzU kzM hkz hchk =>
    chkOpKillA_ok hT ht hn ndW ho hperm hfit ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hfresh hkR (kmCovA_single ha) (kmCovA_single hb) (kzU := kzU) (kzM := kzM) hkz (hs := hs1) (hs' := hs2) hchk
  have hau := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).1
  have hav := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.1
  have havM := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.2.1
  have hbu := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).1
  have hbv := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.1
  have hbvM := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.2.1
  dsimp only at hau hav havM hbu hbv hbvM
  unfold pairKillA at hpk; dsimp only at hpk
  cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
      else chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
        a b (Nat.land a b) kaU kaM kbU kbM kRestU kRestM
        (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => rw [hr0] at hpk; cases hpk
  | some hs1 =>
    rw [hr0] at hpk; dsimp only at hpk
    have ho01 : o = 0 ∨ o = 1 := by omega
    rcases ho01 with rfl | rfl
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
      have hkz := kzA_cov (z := nbA 0 a b) (kzU := Nat.xor (Nat.land ua ub) (Nat.land va vb))
        (kzM := Nat.land (Nat.land ua ub) (Nat.lor vaM vbM))
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1))
        (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.2.1 hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_land, tb_land, tb_land, tb_land, tb_lor, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.land a b).testBit _ != (Nat.land a b).testBit _)) ∧ (_ = ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
        rw [tb_land, tb_land]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs hs1 _ _ hkz hr0
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
      have hkz := kzA_cov (z := nbA 1 a b) (kzU := Nat.xor (Nat.lor ua ub) (Nat.lor va vb))
        (kzM := Nat.land (Nat.lor ua ub) (Nat.land vaM vbM))
        (Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1))
        (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow vaM hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_lor, tb_lor, tb_land, tb_lor, tb_land, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.lor a b).testBit _ != (Nat.lor a b).testBit _)) ∧ (_ = ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
        rw [tb_lor, tb_lor]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs1 hs_out _ _ hkz hpk
theorem goBKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} {a ua va vaM kaU kaM : Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRestU kRestM : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCovA P Q kRestU kRestM (pW ++ bW) ∧
      pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 kRestU kRestM pW bW hs' = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInvA P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goBKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hpk_eq : pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 (Nat.lor prefU sf.1) (Nat.lor prefM sf.2) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem goAKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goAKA allM T k rlen n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        cases hbk0 : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (sf :: sfs) prefU prefM hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (suffOrA tl) prefU prefM hs = some hs1 := by rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAKA allM T k rlen n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem chkBrNotA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a : Nat} {ja : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (ha_lt : a < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (nk : (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).Nodup)
    (rlen_eq : s.length - 1 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + bl ja ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset)
    (hbr : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 1)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a (Nat.xor full a) ja mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset := by
  have hz_lt : Nat.xor full a < 2 ^ 64 := Nat.xor_lt_two_pow (by decide : full < 2 ^ 64) ha_lt
  unfold chkBrNotA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 1) (bl ja)) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 1) (bl ja))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
        · rw [hi] at hbr; cases hbr
        · exact hintNot_soundA ht hn nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidOneRaw (prefWs ++ bsWs) a (Nat.xor full a) ja).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> simp only [kidOneRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidOneRaw_fin]
      refine killMaskM_sound (kidOneRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidOneRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
          · rw [hi] at hbr; cases hbr
          · exact hintNot_soundA ht hn nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + bl ja = 0 := by have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (Nat.xor full a) T0
        · have hne : Nat.xor full a ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem goNotA_ok {allM T k rlenU n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goNotA allM T k rlenU n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
      (x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
      (if Nat.beq (Nat.xor full x.1) 0 || Nat.beq (Nat.xor full x.1) full || mem1 (Nat.xor full x.1) s then some hs'
       else
         let kzU := x.2.2.2.2.1
         let kzM := Nat.land (Nat.sub allM x.2.1) x.2.2.1
         let mU0 := Nat.lor kRU kzU
         let mM0 := Nat.lor kRM kzM
         match chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) true (Nat.lor mU0 x.2.2.2.2.1) (Nat.lor mM0 x.2.2.2.2.2) hs' with
         | none => none
         | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) false mU0 mM0 hs1) = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goNotA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hstep : (if Nat.beq (Nat.xor full hd.1) 0 || Nat.beq (Nat.xor full hd.1) full || mem1 (Nat.xor full hd.1) s then some hs
            else
              let kzU := hd.2.2.2.2.1
              let kzM := Nat.land (Nat.sub allM hd.2.1) hd.2.2.1
              let mU0 := Nat.lor (Nat.lor prefU sf.1) kzU
              let mM0 := Nat.lor (Nat.lor prefM sf.2) kzM
              match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) true (Nat.lor mU0 hd.2.2.2.2.1) (Nat.lor mM0 hd.2.2.2.2.2) hs with
              | none => none
              | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) false mU0 mM0 hs1) with
        | none => rw [hstep] at hgo; cases hgo
        | some hs1 =>
          rw [hstep] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hstep⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goNotA allM T k rlenU n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hst'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' x hx
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hst'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem stStepA {R T E t k next s hs hs_out} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (h : stOKA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) s hs = some hs_out) :
    ImpossibleA (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOKA_ok hB
  unfold stOKA at h; dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWIA (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInvA t.mts t.xts x := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact wInvA_mk t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    cases hgoA : goAKA (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) s [] winfo s (suffOrA winfo) 0 0 hs with
    | none => rw [hgoA] at h; cases h
    | some hs1 =>
      rw [hgoA] at h; dsimp only at h
      rw [allM_eq] at hgoA h
      apply enum_stepA ndW hTm
      · intro hlen_ws a' ha' ka fresh hprop hlen
        rw [List.length_map] at hlen_ws
        have hblt_f : Nat.blt (Nat.add k 1) s.length = false := Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
        simp only [hblt_f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        rw [← hfst] at ham
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hstep⟩ :=
          goNotA_ok winfo s [] 0 0 hs1 hs_out hfst.symm hwinfo (kmCovA_zero t.mts t.xts) h xa hxa
        rw [hfst, List.nil_append, exa] at hperm
        rw [exa] at hstep
        have hns := not_skip_of (W_not a ▸ hprop.1) (W_not a ▸ hprop.2) (W_not a ▸ fresh)
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hstep
        have hxa' : WInvA t.mts t.xts (a, xa.2.1, xa.2.2.1, xa.2.2.2.1, xa.2.2.2.2.1, xa.2.2.2.2.2) := exa ▸ hwinfo xa hxa
        have hkz : KMaskCovA t.mts t.xts xa.2.2.2.2.1 (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1) [Nat.xor full a] := by
          refine kzA_cov hxa'.2.2.2.1 (Nat.and_lt_two_pow _ hxa'.2.1) fun i j hi hj => ?_
          have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
          have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
          simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
          have hfp : full.testBit t.mts[i] = true := by
            have := bit_W ⟨t.mts[i], hpi.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hfq : full.testBit t.xts[j] = true := by
            have := bit_W ⟨t.xts[j], hqj.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hlt_ij : i * t.xts.length + j < t.mts.length * t.xts.length :=
            calc i * t.xts.length + j < i * t.xts.length + t.xts.length := Nat.add_lt_add_left hj _
              _ = (i + 1) * t.xts.length := by rw [Nat.succ_mul]
              _ ≤ t.mts.length * t.xts.length := Nat.mul_le_mul_right _ hi
          have hinv := hxa'.2.2.2.2.2.2 i j hi hj
          rw [tb_land, sub_allM_tb hxa'.1 hlt_ij, hinv.1, hinv.2.1, hinv.2.2.2.1, tb_xor, tb_xor, hfp, hfq]
          exact ⟨by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl,
                 by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl⟩
        have rp : ((s.map W).erase (W a)).Perm ((pW ++ bW).map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have rlen_eq : s.length - 1 = (pW ++ bW).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
        have lenr : ((s.map W).erase (W a)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
        have fits : (pW ++ bW).length + bl ka ≤ k := by
          have h' := hlen; unfold childOne at h'
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
        have ndp : ((a :: (pW ++ bW)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (kidOneW (pW ++ bW) a (Nat.xor full a) ka).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => (W_not a ▸ fresh) ((hperm.map W).mem_iff.mp ?_), kept_nd ka _ _ ndp.2 ndp.1⟩
          rcases mem_kept hm with h' | h'; rw [h']; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ h'
        rw [Nat.add_sub_cancel]
        have heq : (childOne (s.map W) (W a) ka).toFinset = (kidOneW (pW ++ bW) a (Nat.xor full a) ka).toFinset := by
          unfold childOne kidOneW; rw [W_not]; ext v; cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [heq]
        cases h1 : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 1) t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) pW bW a (Nat.xor full a) true
            (Nat.lor (Nat.lor kRU xa.2.2.2.2.1) xa.2.2.2.2.1) (Nat.lor (Nat.lor kRM (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1)) xa.2.2.2.2.2) hs' with
        | none => rw [h1] at hstep; cases hstep
        | some hs2 =>
          rw [h1] at hstep; dsimp only at hstep
          cases ka
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (kmCovA_lor hkR hkz) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) false) hstep
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (by have hc := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_single hxa'); rwa [List.append_assoc] at hc) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) true) h1
      · intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
        have hac : a ≠ c := fun h => hab (by rw [h])
        rw [← hfst] at ham hcm
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨xc, hxc, exc⟩ := List.mem_map.mp hcm
        have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
        have hpairs := goAKA_ok winfo s [] 0 0 hs hs1 hfst.symm hwinfo (kmCovA_zero t.mts t.xts) hgoA xa hxa xc hxc hne_xc
        rw [Nat.add_sub_cancel]
        rcases hpairs with ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hkR (W_nbA d a c ▸ fresh) (W_nbA d a c ▸ hprop.1) (W_nbA d a c ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nbA d a c) ka kb).toFinset := by
            unfold childTwo kidW; rw [W_nbA]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
          rw [e]; exact r
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e := ((List.Perm.swap _ _ _).trans hperm).map W
            have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have hW : W (nbA d c a) = bin d (W a) (W c) := by rw [W_nbA, bin_comm]
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nbA d c a) kb ka).toFinset := by
            unfold childTwo kidW; rw [W_nbA, bin_comm]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
          rw [e]; exact r
theorem levelLoopA_ok {R T E t k next} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoopA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) Ws hs = true →
    LevelNA T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoopA at hl
    cases h1 : stOKA T k t.cuts.length next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStepA hB ht hn h1
      · exact levelLoopA_ok hB ht hn ss hs' hl st hst
def cfgChkA (t : TabsA) (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) && Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) && Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfgA (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : TabsA)
    (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) : Prop :=
  baseOKA T R E = true ∧ TabsPA R T t ∧ n0 = t.cuts.length ∧ M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧ blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧ allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧ cuts = toC16 t.cuts
theorem mkDagCfgA {R T E t n0 blkM M N pow2N repM allM PM QM} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hc : cfgChkA t n0 blkM M N pow2N repM allM PM QM = true) :
    DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM (toC16 t.cuts) := by
  simp only [cfgChkA, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN,
    Nat.eq_of_beq_eq_true hpow, Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep,
    Nat.eq_of_beq_eq_true hall, hPM, hQM, rfl⟩
theorem levelStepA_fast {R T E t k next Wpart n0 nl blkM M N pow2N repM allM PM QM cuts nx}
    (hs : List Nat) (hC : DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM cuts)
    (hI : LevelNA T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts t.perms nx Wpart hs = true) :
    LevelNA T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts⟩ := hC
  subst e0 epow eblk erep eall ePM eQM ecuts hnl hnx
  exact levelLoopA_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat := match get16 cs i with | some v => v | none => 0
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
def unpack32 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let lo := Nat.mod w 18446744073709551616
    let hi := Nat.div w 18446744073709551616
    unpack16 [lo, hi] ++ unpack32 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 8 then let h := get16D pal b; rdNib pal h n bs (h :: acc)
    else if Nat.beq b 8 then let h := Nat.add prev 1; rdNib pal h n bs (h :: acc)
    else if Nat.blt b 11 then
      match bs with
      | x :: rest => let h := get16D pal (Nat.add 8 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 11 then
      match bs with
      | x :: rest => let h := Nat.add prev (Nat.add x 2); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 12 then
      match bs with
      | n0 :: n1 :: n2 :: rest2 => let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 13 then
      match bs with
      | a :: b2 :: rest2 => let h := get16D pal (Nat.add 40 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 => rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 14 then
          match rest with
          | b2 :: rest2 => let h := get16D pal (Nat.add 296 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 => let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 => let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack32 ws) []
def decOne (wt : List (List Nat)) (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, x => get16D wt (Nat.sub (Nat.mod x base) 1) :: decOne wt base f (Nat.div x base)
def decSt (wt : List (List Nat)) (base : Nat) (xs : List Nat) : List (List Nat) :=
  xs.map (decOne wt base 12)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p; unfold PEqualNP.MetaComplexity.tableIndex; rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := fun k => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]; omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r); rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := fun r => by rw [bit_W]; simp only [fOf, sample_ti]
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
  set a0 := bif b0 then 1 else 0; set a1 := bif b1 then 1 else 0; set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0; set a4 := bif b4 then 1 else 0; set a5 := bif b5 then 1 else 0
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
theorem sample_surj (x : Fin 6 → Bool) : sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x; rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem tooSmall_aon {T V : Nat} {E} (hB : baseOKA T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowNA [0, 1, 2, 3, 4, 5] T V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have b := baseOKA_ok hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  have out := get_repA (execute C.gates theInputs) C.output
  rw [goalEq] at out
  obtain ⟨k, u, S, hk, run, sub⟩ := extractA C.gates theInputs legal b.2.2.2 (out.resolve_right (fun hn => hn b.2.2.2))
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.1 a (List.mem_toFinset.mp ha); exact raw_requiredA run theInputs a sub r s hd iso
  have steps := list_runA (eq ▸ run) theInputs b.2.1 rfl
  obtain ⟨q, bank, built, hit, _⟩ := contractionA (observe_proper b.2.2.2) steps (theInputs.map observe) ReachA.start (fun _ h => Or.inl h)
  have bound := hf q bank built hit
  omega
def W_tab : List (List Nat) := [[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0x3333333333333333,0xffffffff00000000,0xa0a0a0a0a0a0a0a0,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0xc0c0c0c0c0c0c0c0,0xffff0f0fffff0f0f,0xffff0000ffff,0x5555555555555555,0xff000000ff000000,0xffffffff],[0xffccffccffccffcc,0xfff0fff0fff0fff0,0x5f5f5f5f5f5f5f5f,0xffffffff33333333,0xcccccccc00000000,0xaaaa0000aaaa0000,0xccffccffccffccff,0x3f3f3f3f3f3f3f3f,0xecececececececec,0xff33ff33ff33ff33,0xffc0ffc0ffc0ffc0,0xcccccccc,0xaa00aa00aa00aa00,0x3030303030303030,0xcfcfcfcfcfcfcfcf,0xffa0ffa0ffa0ffa0],[0xfcfcfcfcfcfcfcfc,0xaaa0aaa0aaa0aaa0,0xffffff00ffffff00,0xff0fff0fff0fff0f,0xffffffffcccccccc,0xf000f000f000f000,0xf3f3f3f3f3f3f3f3,0x8080808080808080,0xffffff00ffffff,0xcc00cc00cc00cc00,0x3300330033003300,0xff30ff30ff30ff30,0xcccc0c0ccccc0c0c,0xf0c0f0c0f0c0f0c0,0x8888888888888888,0xff000000ff00],[0xffffcfcfffffcfcf,0xa2a2a2a2a2a2a2a2,0xaaaaffffaaaaffff,0xa8a8a8a8a8a8a8a8,0xffc0c0c0ffc0c0c0,0xf030f030f030f030,0xf0f0f0f030303030,0xffccff0cffccff0c,0xffff00ffffff00ff,0xb3b3b3b3b3b3b3b3,0xffffffffff00ff00,0xccc0ccc0ccc0ccc0,0x33003300330033,0x3f003f003f003f,0xffffffffa0a0a0a0,0xf0f0fff0f0f0fff0],[0xfffff0f0fffff0f0,0x3f3f3f003f3f3f,0xffcc0000ffcc0000,0x4c4c4c4c4c4c4c4c,0xcccccc0ccccccc0c,0x555f555f555f555f,0xafafafafafafafaf,0xfff00000fff00000,0xffccccccffcccccc,0xffffff0fffffff0f,0x5555ffff5555ffff,0xf0fff0fff0fff0ff,0xfff0f0f0fff0f0f0,0x1313131313131313,0xffffccccffffcccc,0xf0f0f0f0c0c0c0c0],[0xaaaaaaaaa0a0a0a0,0xfffffffff0f0f0f0,0xfff0fff0fff0fff,0xcc80cc80cc80cc80,0x5757575757575757,0xffaaff00ffaaff00,0xaaaaaa00aaaaaa00,0xcf00cf00cf00cf,0xffff1313ffff1313,0xf3f0f3f0f3f0f3f,0xff80ff80ff80ff80,0xff000000ff,0xffffffff30303030,0x333f333f333f333f,0xccccccccc0c0c0c0,0xffffffffc0c0c0c0],[0xcc0ccc0ccc0ccc0c,0xfaf0faf0faf0faf0,0xf000f000f000f0,0xfff00000fff0,0xc0ffc0ffc0ffc0ff,0x5d5d5d5d5d5d5d5d,0xecececec00000000,0xcccccccc80808080,0xffccffcc00000000,0xfc00fc00fc00fc00,0xaa88aa88aa88aa88,0xaa00aa00aa00aa,0xffffaa00ffffaa00,0xff000000ff0000,0xffc00000ffc00000,0xc0f0c0f0c0f0c0f0],[0x2222222222222222,0x3c3c3c3c3c3c3c3c,0x5f005f005f005f,0x2020202020202020,0xaaffaaffaaffaaff,0xc0c0c0c0c0c0c0c,0xcc00cc00cc00cc,0xccccccffccccccff,0xccffccccccffcccc,0xf0fff0f0f0fff0f0,0xaaaa0000aaaa,0xff00ffffff00ffff,0x88aa88aa88aa88aa,0xeecceecceecceecc,0xf0f0f0f3f3f3f3f,0xeeeceeeceeeceeec],[0xffffffffffff0f0f,0xf000f000f000f,0xccfcccfcccfcccfc,0xccff0000ccff0000,0xaaaaa0a0aaaaa0a0,0xff00f000ff00f000,0xeeeeeeeeeeeeeeee,0x3f0c3f0c3f0c3f0c,0xb3a0b3a0b3a0b3a0,0xfcccfcccfcccfccc,0xcccc0000cccc0000,0xffffffff20202020,0xff20ff20ff20ff20,0xf300f300f300f3,0xffecffecffecffec,0xffccffcc],[0xff3fff3fff3fff3f,0x3333030333330303,0xffff3f3fffff3f3f,0xff88ff88ff88ff88,0xaaff00ffaaff00ff,0xaaaa00aaaaaa00aa,0xfafaf0f0fafaf0f0,0xfafafafafafafafa,0xffa00000ffa00000,0xff0f0f0fff0f0f0f,0xa0ffa0ffa0ffa0ff,0xaaa0a0a0aaa0a0a0,0xff333333ff333333,0xc0ccc0ccc0ccc0cc,0xffcc0f0cffcc0f0c,0xf0f0c0c0f0f0c0c0],[0xff00cf00ff00cf00,0xffffcfcf00000000,0xcf00cf00cf00cf00,0xcfcfcfcf00000000,0x3333f3f33333f3f3,0xcccccccccccc0c0c,0xffccffccf0c0f0c0,0x333333333f3f3f3f,0xcccccccccc00cc00,0xf0f0f0f0f000f000,0xffffffff0f0f0f0f,0xec00ec00ec00ec00,0xa000a000a000a000,0xfcf0fcf0fcf0fcf0,0xa0a0a0a0a0a0a0a,0x3300ffff3300ffff],[0xccff0000ccff,0xcceecceecceeccee,0xaaaaffaaaaaaffaa,0xf0f0fffff0f0ffff,0xf0c0c0c0f0c0c0c0,0xccc0c0c0ccc0c0c0,0xf300f300f300f300,0xf3f0f3f0f3f0f3f0,0x3f0f3f0f3f0f3f0f,0xff0f0000ff0f0000,0xa0aaa0aaa0aaa0aa,0xeeee0000eeee0000,0xf0f00000f0f00000,0x55ff55ff55ff55ff,0xffffffff33330303,0x3333330333333303],[0xffccff0c00000000,0x3300f3003300f3,0x2222a2a22222a2a2,0xff00cf00ff00cf,0xff00ff30ff00ff30,0xf0f0f000f0f0f000,0x333333f3333333f3,0xccccccfcccccccfc,0xcfcfcf0fcfcfcf0f,0xcfcfcfcf,0xa080a080a080a080,0x5f4c5f4c5f4c5f4c,0x5f5f5f5f4c4c4c4c,0xffa8ffa8ffa8ffa8,0xffffffffa8a8a8a8,0xffffffcfffffffcf],[0xffcfffcfffcfffcf,0xfff0fff0ccc0ccc0,0xffff0f0fcccc0c0c,0xffffffffaaa0aaa0,0xbbb3bbb3bbb3bbb3,0xfff0fff033303330,0xff33ff33f030f030,0xf3f3f3f3f333f333,0xf0f0f0fcfcfcfcf,0x303000003030,0xf0000000f0,0xfc00fc00fc00fc,0xa8a0a8a0a8a0a8a0,0xcfcccfcccfcccfcc,0xf8f8f8f8f8f8f8f8,0x7777777777777777],[0xf000f000f000f00,0xccddccffccddccff,0x5555ff005555ff00,0xaaaa00ffaaaa00ff,0xaaaaff00aaaaff00,0xff0000ffff0000ff,0xfa00f000fa00f000,0x5500ff005500ff,0x555555ff555555ff,0xffff00aaffff00aa,0xf0ff0000f0ff0000,0xf000ff00f000ff00,0xfa00fa00fa00fa00,0xffe0c0c0ffe0c0c0,0x3fffff003fffff,0xccffcc00ccffcc],[0x3303330333033303,0x80a080a080a080a0,0x3f333f333f333f33,0xe0e0e0e0e0e0e0e0,0xeca0eca0eca0eca0,0x3f003f003f003f00,0xff330000ff330000,0xc000c000c000c000,0x33ff33ff33ff33ff,0x1111ffff1111ffff,0xfcccf000fcccf000,0xcfcf0f0fcfcf0f0f,0x5555000055550000,0xfcfc0000fcfc,0xff555555ff555555,0x2200220022002200],[0xf0f0fafaf0f0fafa,0xfcfc0000fcfc0000,0xffffb3b3ffffb3b3,0xffffffff13131313,0xdf00df00df00df,0xff3cff3cff3cff3c,0xffff1113ffff1113,0xcfcfcfcfcfcf0f0f,0xecececec,0x337f337f337f337f,0xffa0ffa0cc80cc80,0xffb3ffb3ffb3ffb3,0xffccffcca080a080,0x333333337f7f7f7f,0xa0b3a0b3a0b3a0b3,0xff4cff4cff4cff4c],[0xa0a0a0a020202020,0x57005700570057,0x3300330f3f0f3f,0xf000f333f333f,0xeeeceeec00000000,0x1113111311131113,0xcccccccc88808880,0xffa2ffa2ffa2ffa2,0xffffffffa2a2a2a2,0xfcf0fcf0fcf0fcf,0xfff0fff0ff30ff30,0xffffffff3f3f3f3f,0xfffffffff0c0f0c0,0xfff0fff0ffc0ffc0,0xffffffffccc0ccc0,0xffccffccffc0ffc0]]

def s0_T : Nat := 795741901218843403
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,8]
def s0_QM : List Nat := [4,16,32,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := decSt W_tab 289 [0x28fea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 4 := lowSearchA s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 10055284024492657547
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,8,128]
def s1_QM : List Nat := [4,16,32,64]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := decSt W_tab 289 [0x28fea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 289 [0x28fea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12308244115527543503
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SlicePropA s3_R s3_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SlicePropA s3_R s3_T (3689348814741910323,4,[0,3,2]) := mkSliceA (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SlicePropA s3_R s3_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceDA := [(6148914691236517205,4,[1,2,3]),(3689348814741910323,4,[0,3,2]),(17361641481138401520,4,[0,1,3])]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[0,1,2,3,6,7,9,11,13,15],[4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [1,2,4,8,64,128,512,2048,8192,32768]
def s3_QM : List Nat := [16,32,256,1024,4096,16384]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 3 63 10 6 64 18300341342965825 1152921504606846975 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,2,3,4]]
def s3_d_4 : List (List Nat) := decSt W_tab 289 [0x18768df9,0x2e47734]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 2 = s3_d_4.length := by decide +kernel
def s3_d_5 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelNA s3_T 5 s3_d_5 := levelStepA_fast (nl := 2) (nx := s3_x_4) (decHints s3_P 9 [0x488123081]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 6 := lowSearchA s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 12297870429475491839
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(17361641481138401520,6,[0,1,3,4])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[0,2,4,5,8,9,14,15,17,19,29],[12,13,16,18,28])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [1,4,16,32,256,512,16384,32768,131072,524288,536870912]
def s4_QM : List Nat := [4096,8192,65536,262144,268435456]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 1 31 11 5 32 1162219258676257 36028797018963967 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_6 : List (List Nat) := decSt W_tab 289 [0x68099514f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelNA s4_T 6 s4_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 2 [0xde0]) s4_cfg (LevelNA_nil s4_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 7 := lowSearchA s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 10272304543006887566
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[0],[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,128]
def s5_QM : List Nat := [1,16,32,64]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,4,5]]
def s5_d_3 : List (List Nat) := decSt W_tab 289 [0x2922d,0x2e47733,0x3d871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 3 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 289 [0x28fea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 4 [0x8810]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 16932667071001324284
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SlicePropA s6_R s6_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SlicePropA s6_R s6_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceDA := [(6148914691236517205,5,[1,2,3]),(3689348814741910323,4,[0,2,3]),(1085102592571150095,4,[0,1,3])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,0)]),(1,[]),(0,[]),(0,[(2,1,0)]),(2,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[],[1]],[2,3,4,5,6,7,9,11,13,14,15],[0,1,8,10,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,16384,32768]
def s6_QM : List Nat := [1,2,256,1024,4096]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 5 31 11 5 32 1162219258676257 36028797018963967 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,0,5,1,6,7,3,8,9,11,4,10,13,12]]
def s6_d_3 : List (List Nat) := decSt W_tab 289 [0x1877d5cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 289 [0x1b9f47dbc5,0x176b575,0x457579b,0x1a2ae9225,0x172dfbb,0x2e4f5a4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 7 [0x1821112]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 6 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := decSt W_tab 289 [0x1cf4667ec,0x1b9dd643dc,0x17427d2,0x1a2ae13b5,0x2e47734]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 6) (nx := s6_x_4) (decHints s6_P 22 [0x5bb101394b21117b1884806283]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 5 = s6_d_5.length := by decide +kernel
def s6_d_6 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelNA s6_T 6 s6_d_6 := levelStepA_fast (nl := 5) (nx := s6_x_5) (decHints s6_P 16 [0x885299b3005b2943234e0]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 7 := lowSearchA s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 9271927211230527660
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (71777214294589695,4,[0,1,2]) := mkSliceA (w := 0) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(14757395258967641292,4,[0,2,3]),(71777214294589695,4,[0,1,2])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,0)]),(1,[]),(0,[]),(0,[(2,1,0)]),(2,[]),(0,[(2,0,0)])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[2,3,5,7,15],[0,1,4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128,32768]
def s7_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 6 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,1,4,3,0,6,7,11,15,19,21,9,16,17,10,13],[14,18,22,8,20,5,12,28,30,33,34,41,42,43,46,47],[57,67,73,74,76,85,23,24,25,29,31,32,35,37,38,39],[40,45,52,53,54,58,61,63,64,69,71,72,79,80,86,89],[26,27,36,44,48,49,51,56,59,62,65,68,70,75,77,78],[81,82,83,84,87,90,50,55,60,66,88,91,92,93,94,97],[98,101,102,103,104,109,110,118,119,95,96,99,100,105,106,107],[108,111,112,113,114,115,116,117,120,121,122,123,124,125]]
def s7_d_2 : List (List Nat) := decSt W_tab 289 [0x3dc09,0x7ba7b3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelNA s7_T 2 s7_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 2 = s7_d_2.length := by decide +kernel
def s7_d_3 : List (List Nat) := decSt W_tab 289 [0x45756ae,0x2e47acb,0x45efc34,0x1742b6a,0x226c51,0x2271e9,0x26dc3b44,0x3dc09,0x45b3b4d,0x226c46,0x45b2bf7,0x45ba56b,0x1b3ca,0x33cf0579,0x2e47768,0x45b2a5e,0x35c4312]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 6 [0x856855]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 17 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 289 [0x82eec765,0x172df68,0x1ed37ae,0x19e9885a,0x26dc37ab,0x4e6989ea3,0x82eec768,0x190382d,0x3bbd5d9,0x19e9714a,0x19e6de7e,0x26daef28,0x26dc3e71,0x26d9a8e7,0x226c46,0x18769825,0x1742ea2,0x1742b44,0x17e5d3a,0x45efc00,0x98836e17,0x24e12fa,0x19fb428e,0x1aaf27a,0x1a1605e3,0x17465e8,0x19e6de89,0x19e6e421,0x19e970a7,0x1742bae,0x172f15c,0x17437a0,0x2e48702,0x1a206b3,0x1a20c56,0x17a8838,0x2ead79a,0x343ee6360,0x1742ba2,0x33cc7350,0x1a424c6df,0x45b2a5e,0x1742b8f,0x45b2bd8,0x343f231d3,0x1a2ae13e9,0x26daef2e,0x26daf168,0x26dc37ac,0x2bdd27f903,0x2e47768,0x19fb4b93,0x1742eb1,0x343eaa18c,0x172df9b,0x1745ce1,0x2e4ac43,0x98836e1d,0x9884b69b,0x2e47806,0x172e023,0x26daef25,0x172df8c,0x173024b,0x174488f,0x2e497f1,0x343ea9236,0x1822dbe,0x2f27d20,0x172df59,0x462cfe4,0x172df78,0x173145b,0x1cad237,0x7393c9e,0x1742b35,0x3443ead5f,0x343eb0baa,0x1734969,0x3a7b3e7958,0x4ab745d,0x28b416d,0x1ebf3b0,0x343ea909d,0x38797b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 17) (nx := s7_x_3) (decHints s7_P 50 [0x4491988fb44980e81b72b69888888645,0xb8fb4293beb43b8895b4b85878b90bfb,0x29441b192]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 85 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 289 [0x1a2ae13d3,0x2e0a151ea,0xf0620159df,0x1a2ae173d,0x1cf466a58,0x1b9dd64648,0x1a2ae148b,0x1a2b0cf9d,0x1a4211f01,0x343eabb83,0x33faa66f6b,0x1a2ae2ecb,0x1a428951c,0x1d3da128e3,0x1a2ae13be,0x1a2b0a396,0x1a420f2fa,0x343ea8f7c,0x1a2ae1736,0x1a2ca1b07,0x1a2ae17bb,0x33faa66f6e,0x1a2ae1a79,0x1742e97,0x1cf4667ef,0x1a2ae3d78,0x1b9dd643df,0x1a2daac54,0x1d3d9fe060,0x19e6de7e,0x1a2ae1721,0x172df59,0x1a2ae1714,0x172e4f1,0x1a2ae1717,0x1742b35,0x1a2ae1718,0x2e47a97,0x22cca8f8d,0x1d3f117859,0x1a2b0bb4b,0x1a4210aaf,0x2bdd27ff90,0x2bdbb660e6,0x26daef25,0x1cf4670f4,0x1b9dd64ce4,0x1d3da12fa6,0x1a2ae1a7f,0x1a2ae13c3,0x1a2b845b9,0x1a428951d,0x343f2319f,0x1a2ae13df,0x172df7a,0x1cf4693f3,0x98836e14,0x1cf4667f5,0x1cf47b073,0x359be1a3d5,0x29a222059,0x1a2ae3d7e,0x1a2dfc798,0x1a45016fc,0x1a2ae1416,0x1d54a4d66d,0x1a2e4de59,0x1b9dd643e5,0x1b9dd78c63,0x1b9f47dbc5,0x1d3f3e10e2,0x1a2daac5a,0x1a2daae94,0x1d6793d58,0x1a2ae13cd,0x1d3d9fe07a,0x172df68,0x1a2ae51c7,0x1d3d9fe066,0x1d3d9fe2a0,0x1d3da128e4,0x1d3f117846,0x1a2ae142d,0x1a2ae1dda,0x172ebb7,0x1a2ae1ddd,0x17431fb,0x1a2ae1dde,0x2e4815d,0x1d7e84432,0x2a3becc465,0x1a420f0b8,0x343ea8d3a,0x1d7e84675,0x2a3becc6a8,0x1a2b0a157,0x176b575,0x1a2b0a158,0x2e704d7,0x1a2ae145a,0x1a2ae5e36,0x1a2ae1421,0x3a79cce16f,0x1d8a6843e3e,0x343ea909d,0x1a420f4c1,0x1747254,0x1a420f488,0x1cc6711b1,0x1a420f4f3,0x3a79ce29f6,0x1a2ae13b4,0x1a420f41c,0x457579b,0x1a2ae1417,0x1a2ae1422,0x1a2ae140e,0x343ea9220,0x343ea922b,0x343ea9217]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 85) (nx := s7_x_4) (decHints s7_P 235 [0x8883b9b0888ab088770397b108866115,0x8ba908088881bbb090a885b29888888,0x50d08b1d035a083ba1d01aebfa888a1d,0xd7b0b6b92b82b60d000d1bab2a883b2b,0xa2a0d8a88a298888a0d1b5b69e1d19e2,0xd81d8e0d103d1002d00d28b0dfa02de,0x8b8af9113d91d12d81be0df0d0201d1f,0x2a811d1a09a20d8888bd0d0490a9a10d,0x2041baa8050d388aa10d931d40d0821d,0x4a5baa3141d3a2b172d80d62d70d0bba,0x8b31d6ada48b2d90da2db1d0884bba21,0xd6b82d08c2d335b41d80332b5a7a2d44,0xdad1dd2d2c1d12bca271d361]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 120 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 289 [0x1a2ae13da,0x1a2ae13b3,0x172df4e,0x1a2ae13c8,0x1a2ae1a76,0x1cf4667ec,0x1a2ae3d75,0x1b9dd643dc,0x1a2daac51,0x1d3d9fe05d,0x172df54,0x1a2ae13b1,0x172e18e,0x1a2ae13b4,0x17427d2,0x1a2ae13b5,0x2e47734]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 120) (nx := s7_x_5) (decHints s7_P 296 [0xdb00039ab215889b0886b05b002b285,0x212888888888888888888888829088eb,0xd188c1d288beb05286a0290d20059b1d,0x12d218be1d1003d102d0a698888888e1,0xd29a221e0d13d2220d0222d101d1f0d1,0xa0218ba1aa1821d21a0d042d30d72832,0xb0d08851d8b8dbdb241d2862d2ca2121,0x5b2b4b2b7bc0d4e08888b2d2ca1ab21d,0x2d1f1d60d17924d114d1818888871d00,0x2dd96ad970d2944d134d12b186b71d13,0x80da984d2174d00888889bd2d1b815b7,0x37a3898888a4d3886b8b3b5bdb5b8a38,0x4a225d115d088eb3b3b43d80f4d3b11d,0x49b255d245d23b7b4b8b4bc2d252d242,0x7b4b4b2b63d4025bd0d45aea]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 17 = s7_d_6.length := by decide +kernel
def s7_d_7 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelNA s7_T 7 s7_d_7 := levelStepA_fast (nl := 17) (nx := s7_x_6) (decHints s7_P 21 [0x888888cb0888886b05b08605]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 8 := lowSearchA s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 12163282290579646668
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s8_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 48414434739880108
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (71777214294589695,4,[0,1,2]) := mkSliceA (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceDA := [(71777214294589695,4,[0,1,2]),(14757395258967641292,4,[0,2,3])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128]
def s9_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 2 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4e,0x172df54,0x17427d2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 3 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 9 [0x41301802]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 6 := lowSearchA s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 9998143732328729280
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceDA := [(14757395258967641292,4,[0,2,3]),(12297829382473034410,4,[1,3,2])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[],[0,2]],[6,7,9,11,15],[0,1,2,3,4,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,128,512,2048,32768]
def s10_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 2 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,2,3,5,0,7,9,14,4,18,10,12,8,13,21,23],[20,11,26,28,15,16,6,17,19]]
def s10_d_2 : List (List Nat) := decSt W_tab 289 [0xe25db]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelNA s10_T 2 s10_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_2 : 1 = s10_d_2.length := by decide +kernel
def s10_d_3 : List (List Nat) := decSt W_tab 289 [0x307a2e,0x2e49295]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelNA s10_T 3 s10_d_3 := levelStepA_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 2 [0x11]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 : List (List Nat) := decSt W_tab 289 [0x2e0c7c0a,0x17e59d9,0x172e86b,0x3110fe8,0x172e1a0,0x172fca6,0x2eea93c,0x2e4924c,0x1a2ae13fe,0x172df68,0x172ebb7,0x2e4815d,0x2e704d7,0x2e4f5a4,0x457579b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 5 [0x32811]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 15 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 289 [0x1a2ae13da,0x1a2ae13b3,0x1a2ae13c8,0x172df63,0x1a2daac51,0x1d3d9fe05d,0x172e18e,0x1a2ae13b5,0x2e47734]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 15) (nx := s10_x_4) (decHints s10_P 28 [0x4b607eb9b054db829db36eb5eb3cb881,0xb8ab049]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 9 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 9) (nx := s10_x_5) (decHints s10_P 22 [0x8688b6b4eb084b4ab48ab081b0201]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 12320910682756000508
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s11_QM : List Nat := [1,2,256,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 12153751878406687984
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (12297829382473034410,7,[1,2,4,3]) := mkSliceA (w := 1) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (3689348814741910323,8,[0,2,4,3]) := mkSliceA (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SlicePropA s12_R s12_T (5787213827046133840,4,[1,3,4]) := mkSliceA (w := 4) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SlicePropA s12_R s12_T (18374966859414961920,5,[0,1,2,4]) := mkSliceA (w := 8) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SlicePropA s12_R s12_T (93823560602965,4,[1,2,3]) := mkSliceA (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SlicePropA s12_R s12_T (723401728380766730,4,[1,4,3]) := mkSliceA (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SlicePropA s12_R s12_T (14355442858917939,4,[0,2,4]) := mkSliceA (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SlicePropA s12_R s12_T (6148914691236517205,6,[1,2,3,4]) := mkSliceA (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SlicePropA s12_R s12_T (1085102592571150095,7,[0,1,3,4]) := mkSliceA (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SlicePropA s12_R s12_T (2459565876494606882,5,[2,4,3]) := mkSliceA (w := 1) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SlicePropA s12_R s12_T (868082074056920076,4,[0,3,4]) := mkSliceA (w := 2) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SlicePropA s12_R s12_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SlicePropA s12_R s12_T (187647121205930,4,[1,2,3]) := mkSliceA (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_14 : SlicePropA s12_R s12_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_15 : SlicePropA s12_R s12_T (3472328296227680304,4,[0,4,3]) := mkSliceA (w := 4) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_16 : SlicePropA s12_R s12_T (57421771435671756,4,[0,2,4]) := mkSliceA (w := 2) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceDA := [(12297829382473034410,7,[1,2,4,3]),(3689348814741910323,8,[0,2,4,3]),(17294086455919964160,4,[0,1,4]),(5787213827046133840,4,[1,3,4]),(18374966859414961920,5,[0,1,2,4]),(93823560602965,4,[1,2,3]),(723401728380766730,4,[1,4,3]),(14355442858917939,4,[0,2,4]),(6148914691236517205,6,[1,2,3,4]),(1085102592571150095,7,[0,1,3,4]),(2459565876494606882,5,[2,4,3]),(868082074056920076,4,[0,3,4]),(17361641481138401520,6,[0,1,3,4]),(187647121205930,4,[1,2,3]),(14757395258967641292,5,[0,2,3,4]),(3472328296227680304,4,[0,4,3]),(57421771435671756,4,[0,2,4])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_16
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,3,0),(1,4,0)]),(1,[(0,0,2),(2,3,0),(2,2,0)]),(0,[(1,1,3),(2,3,0),(1,5,0)]),(0,[(1,3,2),(2,3,0),(1,5,0)]),(2,[]),(3,[]),(4,[]),(0,[]),(5,[]),(1,[(2,2,0)]),(6,[]),(0,[(2,3,0)]),(7,[]),(1,[(0,0,2),(1,4,1),(0,5,3)]),(1,[(0,0,2),(2,1,0)]),(1,[(0,0,2),(2,3,0)]),(1,[(0,0,2),(2,2,0)]),(1,[(0,0,2),(1,1,3),(0,5,2)]),(1,[(0,0,2),(1,1,2),(0,3,5)]),(1,[(0,0,2),(0,3,2),(1,3,2)]),(1,[(0,0,2),(2,4,0)]),(1,[(0,0,2),(2,4,0),(2,1,0)]),(8,[]),(1,[(0,0,2),(2,4,0),(2,3,0)]),(8,[(2,2,0)]),(1,[(0,0,2),(2,4,0),(2,2,0)]),(1,[(0,0,2),(2,1,0),(2,3,0)]),(0,[(2,1,0),(2,2,0)]),(1,[(0,0,2),(2,1,0),(2,2,0)]),(9,[(0,0,3)]),(10,[]),(1,[(0,0,2)]),(9,[(0,0,3),(2,2,0)]),(0,[(2,3,0),(2,2,0)]),(0,[(1,3,2)]),(1,[(2,0,0),(2,3,0)]),(1,[(2,0,0),(2,2,0)]),(11,[]),(9,[]),(0,[(1,1,3),(2,3,0)]),(1,[(2,3,0),(2,2,0)]),(12,[]),(1,[(2,2,0),(1,4,0)]),(13,[]),(12,[(2,3,0)]),(1,[(1,1,2),(0,0,4),(2,3,0)]),(1,[(1,1,2),(0,0,4),(2,2,0)]),(1,[(1,1,2),(0,3,4),(2,0,0)]),(1,[(1,1,2),(0,3,4),(2,2,0)]),(9,[(0,0,3),(2,3,0)]),(1,[(1,3,2),(0,0,4),(2,5,0)]),(1,[(1,3,2),(0,0,4),(2,2,0)]),(1,[(1,3,2),(0,0,4),(2,1,0)]),(1,[(1,3,2),(0,0,4),(2,3,0)]),(1,[(2,0,0),(2,1,0)]),(1,[(2,1,0),(2,2,0)]),(1,[(2,3,0),(0,4,2)]),(1,[(1,3,2)]),(0,[(1,3,2),(2,3,0)]),(1,[]),(14,[]),(1,[(2,0,0),(2,1,0),(2,3,0)]),(0,[(2,1,0),(2,3,0)]),(1,[(2,0,0),(2,1,0),(2,2,0)]),(9,[(2,3,0)]),(1,[(2,0,0),(2,3,0),(2,2,0)]),(9,[(2,0,0),(2,2,0)]),(15,[]),(1,[(2,1,0),(2,3,0),(2,2,0)]),(1,[(2,1,0),(2,3,0)]),(1,[(2,1,0),(2,2,0),(1,5,0)]),(1,[(2,3,0),(2,2,0),(1,5,0)]),(9,[(2,2,0),(2,3,0)]),(16,[]),(1,[(2,3,0),(0,4,2),(1,5,1)]),(1,[(2,2,0),(0,4,3),(1,5,1)]),(1,[(0,0,3),(1,4,2)]),(1,[(0,0,3),(1,3,2)]),(1,[(0,0,3),(2,1,0)]),(1,[(0,0,3),(2,2,0)]),(0,[(2,2,0)]),(1,[(0,0,2),(1,4,3)]),(0,[(2,1,0)]),(9,[(2,2,0)]),(1,[(0,0,2),(1,4,1)]),(1,[(0,0,2),(1,2,3)]),(1,[(0,0,2),(1,1,3)]),(1,[(0,0,2),(1,1,2)]),(1,[(0,0,2),(0,3,2)]),(9,[(0,0,3),(2,4,0)]),(9,[(1,2,3)]),(1,[(1,1,3),(1,3,2)]),(1,[(1,1,3),(0,4,2)]),(0,[(1,1,3)]),(1,[(1,1,3),(2,0,0)]),(9,[(2,0,0)]),(1,[(2,3,0)]),(1,[(1,1,3),(2,3,0)]),(1,[(1,1,3),(2,2,0)]),(1,[(1,1,2),(0,0,4)]),(1,[(1,1,2),(0,3,4)]),(0,[(1,1,2)]),(1,[(1,1,2),(2,0,0)]),(1,[(1,1,2),(2,3,0)]),(1,[(1,1,2),(2,2,0)]),(1,[(0,3,2),(1,3,2)]),(1,[(0,3,2),(2,0,0)]),(1,[(0,3,2),(2,1,0)]),(1,[(0,3,2),(2,2,0)]),(1,[(1,3,2),(0,0,4)]),(1,[(1,3,2),(2,0,0)]),(1,[(2,1,0)]),(1,[(1,3,2),(2,1,0)]),(1,[(1,3,2),(2,3,0)]),(1,[(2,2,0),(0,4,3)]),(1,[(1,3,2),(2,2,0)]),(1,[(1,3,2),(2,4,0)]),(9,[(2,0,0),(2,3,0)]),(1,[(2,3,0),(0,4,0)]),(9,[(2,2,0),(1,4,1)]),(1,[(2,2,0),(1,4,3)]),(1,[(2,2,0),(0,4,0)]),(9,[(2,3,0),(1,4,0)]),(1,[(2,2,0),(1,4,1)]),(1,[(0,0,3)]),(1,[(1,1,3)]),(1,[(1,1,2)]),(1,[(0,3,2)]),(9,[(0,2,3)]),(1,[(2,0,0)])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[4,5,6,10,11,14,17,19,21,23,27,29,31],[0,1,2,3,8,9,12,13,16,18,20,22,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,1024,2048,16384,131072,524288,2097152,8388608,134217728,536870912,2147483648]
def s12_QM : List Nat := [1,2,4,8,256,512,4096,8192,65536,262144,1048576,4194304,33554432,67108864,268435456,1073741824]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 130 65535 13 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,268435455]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[8,6,12,5,22,4,7,38,41,11,40,9,59,64,10,30],[96,15,24,37,43,44,35,60,73,16,31,83,1,29,80,132],[0,67,131,33,55,57,130,36,42,136,139,14,27,134,135,140],[69,133,137,109,111,138,141,142,20,147,150,151,153,154,157,158],[160,169,171,172,54,173,189,190,192,72,82,85,143,144,155,159],[162,164,165,166,167,175,176,178,179,180,181,182,183,184,186,188],[207,145,146,148,149,152,156,32,34,163,170,185,187,191,193,194],[196,197,199,200,203,204,206,208,209,212,214,81,95,114,115,161],[168,49,177,62,66,198,201,205,210,211,213,110,125,129,174,195],[202,77,90,105,215,126,51,56,71,75,79,86,88,93,94,98],[99,101,106,216,217,218,219,108,225,226,227,229,231,232,234,236],[237,238,239,243,248,249,117,254,257,258,272,119,120,122,124,127],[17,21,23,25,26,28,46,61,63,65,68,70,76,78,84,87],[92,102,104,107,221,222,223,224,228,113,230,233,240,241,242,244],[245,246,247,250,251,252,253,255,256,259,260,261,262,263,264,265],[266,269,270,273,274,275,276,277,280,281,282,283,286,287,289,292],[293,295,296,299,300,301,302,121,304,123,309,2,3,13,18,19],[39,45,47,48,50,52,53,58,74,89,91,97,100,103,220,112],[235,116,267,268,271,278,279,118,284,285,288,290,291,294,297,298],[303,305,306,307,308,128]]
def s12_d_3 : List (List Nat) := decSt W_tab 289 [0x2fe07d3,0x5c3140fa,0x612e7ee]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelNA s12_T 3 s12_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 3 = s12_d_3.length := by decide +kernel
def s12_d_4 : List (List Nat) := decSt W_tab 289 [0x8bb0b89ad2,0x1d3f2b088e,0x344003c69,0x38db8e6d1f,0x1a2c7a4a0,0x1a2c7a4a1,0x360c6732c,0x67f6d42350,0x6822466a6,0x682249a60,0x6db579fcd,0x5c312dc9,0x6db3e56a4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 3) (nx := s12_x_3) (decHints s12_P 9 [0x8aa7a0beaaa8eaea]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 13 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 289 [0x1d8c34a8082,0x6fae3c329,0x9db263a09028,0x6809a4d1f,0x74f3988ead,0x6990ead65,0x210432ce7164,0x1a2ae2740,0x68099522d,0x38de5449b6,0x402fbf02f915,0x68099522e,0x68099d575,0x683d6ff65,0x1a47a29e5,0x680996829,0x68224b552,0x34443c787,0x680b42a1b,0x6a059a784,0x4ff0f2b79,0x1d8c3601d47,0x1a2c82034,0x7572d2e5a81,0x1a2c7a3fd,0x3afc443d082,0x6822508e8,0x6ec80a95f,0x5c99a7bccc,0x36152ad1d,0x360c66fa6,0x682a15e5f,0x72eb031e1,0x1a2af1098,0x1fbe16067,0x6990ead5d,0x772c991abe1,0x1d3f2af55d,0x758ce51489c,0x3448db241,0x7ca105314,0x1a48974f1,0x344531293,0x38de5449ae,0x68099d56d,0x4032fd272352,0x38db8e59ee,0x1a3432f6d,0x680b42113,0x6a04f757c,0x4f38cb071,0x1a2c79af5,0x6ec80a957,0x5c99a7bcc4,0x360bc3d9e,0x682a15557,0x72eb028d9,0x1fbe1575f,0x1c0e727b3,0x5c99c26bc2,0x25625a201c,0x684369470,0x528c82976,0x7572d2e47f3,0x7572d2e7b3e,0x7572d2e47f4,0x758eb177f5f,0x1a2c7c4ba,0x360b0c8db,0x758ce8be816,0x7bd81252f83,0x67f6be78ff,0x43fb0d510,0x7b72d86a97,0x5c96e1cd04,0x360b0c907,0x360eb6503,0x3edaf2877,0x5c9a40949f,0xc62a6bee39,0x344a35c92,0x3ec3ed916,0x680e8553b,0x1fbe18124,0x1fbe211a4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 13) (nx := s12_x_4) (decHints s12_P 51 [0xd8a50d4a4a90d87a4aaa8aa4aeaea8a,0xbaad0d3eda0d4a10d4baa4aea860d8a9,0x8a10d20d3b60d8a4a3b50d590d4ed7a5,0x82ba0d70d1b20d8e0d]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 85 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decSt W_tab 289 [0xc7e17c098763,0xc7e17d79d6c5,0x4032fe809d35,0x758ce515e07,0x75a711a187c,0x1da494d0f9c,0x3afabe6be5e,0x9db0c24e67ce,0x75a71112cb5,0x1da494423d5,0x7572d2e4759,0x21593fb5ad558,0x758eb178962,0x3afabddd297,0x758768a8387,0x84acd369100,0x2caa5698820,0x7e1399584dd,0x7e13b05d43f,0x7572d14de48,0x9db0c24e7aff,0x4033141153d4,0x74f226e3a4,0x772c97841fb,0x2102917c5c3b,0x757eafc6fc6,0x77348b10124a,0x772fabb33cca,0x402e3063902e,0x7573fc8e556,0x76dea1b6c78,0x4032fb9c0e98,0x4032fb9d6a0a,0x4032fd0db96c,0x402e1db0e3ec,0x7572d14ddbc,0x6809ae8dc,0x7572d15193f,0x6820b383e,0x1a2ae62be,0x7572e9d54f1,0x6839373f0,0x7572e9d54f4,0x1a4369e70,0x7572d156cd5,0x7572d2e5a7e,0x6809967f4,0x688974d0fa39,0x84969e48df4b7,0x1d8a699e9b3,0x758cf08da5e,0x68224797d,0x7d0fd25b735,0x758ce66f2f7,0x68897642a542,0x758ce66f296,0x344003c12,0x7572d14dd90,0x1d8a699ed39,0x4033141153cc,0x4049ba14354c,0x7ca7dff3200,0x772c97838f3,0x2102917c5333,0x6990ead54,0x68898d463f99,0x8689570acd217,0x210432b8c713,0x772c9782ef0,0x7572d14ca93,0x2102917c7cf8,0x210432b8ca99,0x1d8a684431c,0x6820b79b8,0x1a2aea438,0x757eafc6fbe,0x2af0906105e,0x77348b100942,0x772fabb333c2,0x77314cefa7a2,0x772fabb35d87,0x402e30639026,0x40330fc1ae27,0x76dea1b5999,0x7573fc8dc4e,0x76dea1b6370,0x7572e87aabf,0x76deb8e39ae,0x1edc3c130ce,0x1b840aebbe30,0x4032fb9c0f36,0x402e1db12d4d,0x6809af668,0x6820b45ca,0x1a2ae704a,0x4032fb9d6102,0x4032fd0db064,0x402e1db0dae4,0x7572d14d4b4,0x402e1f23b122,0x38de5449a5,0x48798fac68a8a8,0x402fbeed4ec4,0x402e1db104a9,0x1d8a6844314,0x68099d564,0x7572e9322e9,0x6838941e8,0x7572e9322ec,0x1a42c6c68,0x7572d2e5176,0x6809967ec,0x688974d0fa31,0x1d8a68fb7ab,0x682247075,0x7d0fd25ae2d,0x758ce5cc0ef,0x688976429c3a,0x758ce5cc08e,0x343f60a0a,0x7572d14d488,0x1d8a68fbb31,0x680b416ea,0x688974d242af,0x1da493393a9,0x6a043fd33,0x688977b57278,0x75a71009c8c,0x4e699e608,0x7572ec24a51,0x7572e87aac6,0x1da4933977a,0x1a45b93cd,0x1da4933972f,0xe35d66910e1b,0x8496a013e7dfa,0x1d8c34a72f6,0x7572d2e47c0,0x7572d2ed6a7,0x7572d2e4750,0x1a2c790cc,0x68099d685,0x688496e5bc91,0x84969e4b2ea14,0x84b40e9c29615,0x1d8a6bedf10,0x3afabce8b11,0xe35f065aabbd,0x682e9efa7,0x1ad12a2839e62,0x688976429273,0x3afabcef62d,0x6ec80a94e,0x5c99a7bcbb,0x758eb17fda9,0x758ebb95070,0x758eb177bd9,0x360b0c555,0x8d33b5dd823,0x8b5c898a1d8d,0x682a14b2e,0x72eb01eb0,0x688976429275,0x3afabcef86f,0x6820b8ce9,0x688638223a9a,0x758ce8be7f3,0x3afabce8b3d,0x3afabf6096a,0x3afabce8b5c,0x34425316f,0x14a0c97f8a6f5,0x7572d14fe4d,0x757864803ba,0x1d8a6bee296,0x1d9f5b9ec84,0x1d8a7620316,0x23d59582a26,0x1fbe14d36,0xe35d651e2dd7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := levelStepA_fast (nl := 85) (nx := s12_x_5) (decHints s12_P 548 [0x7a1a87a99aa80b1924aea19ea1888883,0xed10d1a80b50d9960d050d3ab308b630,0x89b3b38870d1a70d9920d30d01dd0d86,0x4b9d2b42dab19419a9a3da9d8842deb3,0x9fb6921dc9d42d4b3c3dc9d81b52dfb0,0xdd3ddb99aa31d995a21dd9d52d03d9d6,0xd1970d4a41d195a841d99b3d2a4b2b60,0x9888e3df3de3d10d0e4a7a51d4a31d62,0x81d19ba19f3d71d82b61d9bc3d99a3d9,0x2d50d06962d814d304d21d4a11d04a19,0x5d878b2d1b9b9a2d1b91b9b960d88e9a,0x45b58800d85da0d09629c2d2910db2d8,0xdc9198aed91dd9e9d04e9d091d59ed0b,0xed0b43b1a1d5ded34538ced624d95d91,0x6be919d1dc1d698a1de6d04e6d0b1d5e,0xd18d2d5dad1d11f6d120dcaa1d66d4fa,0x9f0da5d800d14d29b1de2d2970dd2dfe,0x3df9d5869b5d03df9d8a5d1b9f966d14,0x2d79e98ae913d0ad590690ad52d40d31,0xe98a833d1ad23d1b623de9f2d79f96ba,0x53d11d7ba9c5d1943d81b33d3b03de91,0xf2df959ab9b3db944d03413d1ad29019,0xd80d03d1b9c3de1d52ad73d30973d5b9,0x2ad13d29595f1d02d21db5d54d5e1df1,0xfb40d5902d3ad40d0693ad0efb69795d,0xdea2876d8a8a864d15d3d292931d8a9b,0xd3923df929c2d3929894d87bb2d29841,0xb4d07d4a74da4d59001b9f9014902973,0xa112d29d5de5dba1907d94d62d84da4d,0x959a33d252261d86d0a286d50a0b4a90,0xd4d8a1572d222dbe1d243d2e271dc4db,0xa1c4d10a2f1d2953d291c4d8f5d2981d,0xd50fd63d0982df4d183d50a34df975d0,0x2d4bd4d06d54d20b41920b83df4d0a05,0xd02d07dba019babae4dbaf5d16dba4a1,0x17d17d26d25d25dd9bbb4d92dbba4d15,0xe5dd917d44d09]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 180 = s12_d_6.length := by decide +kernel
def s12_d_7 : List (List Nat) := decSt W_tab 289 [0xc7e17c083edc,0x48798e0b2c2aaf,0x4032fd0da64e,0x7572e87c133,0x758ce515db5,0x1d8a68454d5,0x7e139942925,0x48798e0b2c2aa8,0x7572e87b94c,0x84969e47857ef,0x758ce5155ce,0x1d8a6844cee,0x7580371b537,0x7e139942936,0x772c80696f2,0x7734899e6741,0x7573fc789af,0x4032fb9c0e63,0x680995195,0x6809aad07,0x7572d14dd6a,0x6820afc69,0x7572d14dd6d,0x1a2ae26e9,0x86893e2231370,0x4033141153c3,0x7ca7c8d9a17,0x772c80696ea,0x772c9782eca,0x86893cf70540e,0x2102917c490a,0x6809951cf,0x86924f6e853c9f,0x757eafc6fb5,0x7734899e6739,0x77348b0fff19,0x86924f5bd27d3d,0x772fabb32999,0x8d4c19b8e178b,0x48798e1ddeea01,0x402e3063901d,0x40330fc065a0,0x7573fc789a7,0x7573fc8d225,0x7572d14ca58,0x76dea1b5947,0x1edc24e5067,0x48798e0b2c2ae9,0x4032fb9c0ea4,0x6809951a1,0x4032fb9c0e5b,0x4032fb9d56d9,0x4032fd0da63b,0x48798e0b2c2a9f,0x402e1db0d0bb,0x7572d14ca8b,0x6809aa3ff,0x7572d14d462,0x6820af361,0x7572d14d465,0x1a2ae1de1,0x7572e87aaa0,0x6837dc99f,0x7572e87aaa3,0x1a420f41f,0x7572d2e474d,0x6809967e3,0x7572d14ca9d,0x688974d0fa28,0x84969e4784a66,0x1d8a6843f62,0x758ce5148a4,0x68224664c,0x7d0fd25a404,0x758ce5148a6,0x688976429211,0x758ce514845,0x343ea91c1,0x7572d14fe2a,0x84969e4784dec,0x7572d14ca5f,0x81ef181644b,0x1d8a6844333,0x1a2ae47a6,0x2f9bf402f8c,0x1d8a68442e8,0xe35d651e2db4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelNA s12_T 7 s12_d_7 := levelStepA_fast (nl := 180) (nx := s12_x_6) (decHints s12_P 1728 [0x96d4008ea4ad41601b708490a4ad62e4,0xa3b9370990d07a96d0096d6000596d79,0x9aa252e28162850d5ad3367a5ad8569e,0x27d08627d6a0d9027d2e00b50d81926a,0xd11535d41601b7184914911462e4860d,0xd22d6922d322d853b933379b796400a0,0xb21e0d2b19a91270d64248d0d7b33630,0xd0d2b19fb60e19bb19a958b0a2f0d19a,0x861ac90c90c90a0d0d906b86608603b,0x36ad436352d05a6ad3793440b0b20d6b,0x32d6035a335d2a35d7935d35d44893d3,0x5a5a332a37937d37d3343388811d35d4,0x35a3797ad3351d341d337d33d3d0331d,0x71d03047d47d7986438e3d37ad3362d0,0x31d32d2a32d790e32d0081d072d47d00,0xb00edb3bb65e488882d32d75d071d35a,0xa33391d088b2d301dbb6475d03031fda,0xdb2d3631b72d2e30d11d37b35a35a35,0x9a5d035ae2d99d2d7966d488824d30d3,0x13da986b24d992b1b5b41dfb1e99b3da,0x3dfb1e9993d7b99a98833df3d23d9999,0x4d35a0796608cba1dfb999985dfb699e,0x7b66a05b4bb1d6b092d061d06b06b04,0x86051d95d2e1a21d0a3d06b0073d095d,0xd1e15131d0a6d725b4bd1d95d1a1a91d,0x98add3d03641f1d152fde1d7170117a6,0xd357d4630054d098ad0017070091b784,0x2d367d730e1d45d45d3b37937967d67,0x189120a41d1a93a76d711774db9164d3,0x1d098d5d0957d884d153fd02d7154d3a,0x77d8c905908e5dd92b84dd90f1d59395,0x4e4d994d5977d64d75959d939d93977d,0x90987d9a44501e0987d0587d9a090946,0x70091b74fd25b84962d6470d4d0c4d50,0x6945d3799ad3463697d3e4d22092f5d5,0x55c4d5a9e3d3a21553883d39ad73f5d0,0x6d0061d70997d505d55fd83d73a50a2,0x4d7d9e4d59d939aad8c9d4dd90075907,0x1125216d1112b6d071d05905d59aadf,0xa7da7d7904626d0015db6d05b6db6d00,0xb99a72d3b37090c6d025da7d0016d369,0x10201b78496488b7dbad25d015d5bad,0xd2c6d0522281d1922122202b7d200022,0xd7df7d00d90f7df7d00010100e7d2c7,0xd6fd011511b0d1b0d1132d0b0d100e7d,0x3015b0d01b0db0d3b0d464e41cad15b0,0x4604d604d0fad0ead1dad3b0db0d4410,0x8d36d1016d369e1d36d7936d7936d36d,0xd5b9c0d59a5569dad5382d7a70958880,0x1a914d1e152bd1bd11538d57fd08d115,0x92d2104d1848d51bd18d115189121ead,0xd3965d65dc91bcad00255d020b48d080,0x68140b1b38d65d28d1d959f1d65d3965,0xd0bd126d1e1a2d90d21111b78fdf9149,0x322d3b33b3693b33b33b3696968d159f,0xd6b4688878dc1deb71b6699b25d2ec1d,0xbc6d02dc5d1ee90e196bd03695bde94b,0x4e19888bdc5d7bde9e919195b78de919,0x8689b88dc5de9e9892b61983dc5d1ee9,0xa028d0f4d0fa0fa06a000bbd30b06b44,0xa0c90c90c90cbd0e8d0fa91d008b98df,0xb37094b2ba8de8dfafa886064de8d2ef,0x7d580d580d24d550d55ebd5dbdb959a3,0x3a50cd5fbd80d5b5d555f8d80d78d15c,0xd8957580d5bb5da1dd0d80d80d3a53a5,0xdb99a22d691cd3709809d80d80d88db5,0xca98d09bd7d0eca40d8b1d20d595952c,0xdca3e5985cdcaca4cd40d3cd595909d,0xbf8dcacaa8d40d395977b0eca40d60d4,0xf9887cd524bd12128912d2d122121212,0x4d1b9f9bfd49892f9b98ae2d70d125b9,0x6489cd891dbdb949f95bd8a2bd125b97,0x4a5d2015f6d01e1011090917cfdf9149,0x229d2ebd26bd20121b72776d84922642,0xf2de0d29d09cd297cd12ccd1919bcd01,0x298cd39c9088dcd00b8abe7d84d0e298,0x8d29b8d12994d12d1e5bba10dd959acd,0xd5ffd1941a90dd13b1efd151dfd0a11f,0x239d8a23df0d539d283dd212dd21211d,0x2dd2284ddfbd58927bd8a891539d210f,0x113b16dd2528bd09220f52233d2ab251,0xd8dd5f6d9bd1143d7dd1140f51130f0a,0xd223a23a22250f2a953d7dd123dd220d,0x5b4dd58b0a81919addab2129dd0cd2ab,0x9d29c8d02905d12d295bba834d42d0b,0x5dd295bba1ddddd12d2929cddba8860f,0x29d8dba3929890e5bba12d29296dd12d,0x6d000d000d6b3e0edd00b07919d12d29,0x73d0edd65d80fc9addcb1cd00d03bd00,0xd220d5d2244d0120909278496624ccd0,0x9d001111b717849149186455d22cd2bb,0xdbdd3cdfdd040fdd00c90c90c9001154,0xd2e00d06a6a06a6a06a6a00ed059d000,0x5900cddbb4cd59d00d00d6a860b4d59,0x6ac9a0f0ddd0591ed009090fd91ed080,0xe5d55d55d02ed00edc0fd9b0f5955d39,0x590803949d002ed00bb5cd55dcbd229d,0xbb6cd49d010590]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 87 = s12_d_7.length := by decide +kernel
def s12_d_8 : List (List Nat) := decSt W_tab 289 [0x7572d14ca4c,0x7572d14ca45,0x680995160,0x772c80696e1,0x7734899e6730,0x7573fc7899e,0x4032fb9c0e52,0x680995158,0x6809a99d6,0x7572d14ca39,0x6820ae938,0x7572d14ca3c,0x1a2ae13b8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelNA s12_T 8 s12_d_8 := levelStepA_fast (nl := 87) (nx := s12_x_7) (decHints s12_P 528 [0x9269d79379645e6ea4440947469d4494,0x60d050d290d369d7966448aa030320a7,0x792e6466646664610d444094747b4494,0x88d0d38796644a0d03035a8792a8793,0xd48893d5a52d5a4e2a42d4f0d47b4e0d,0xd36094098377746d38888c3d5a2a2ab3,0x9a09094909490946d146d9a1b7757d52,0x746d9a61d30909e3d0962d151d3e746d,0x40997d93d853777d6d3872d090971d17,0x709094909d6d9a5d6d9a1b7760975d09,0x88a2d577d6d9a92d3090914d09582d3e,0x79d24900a20a3d0c986040c90c900909,0x2b1d0885b82d051d20985d700a0279d2,0xd18aa5a6ddadae2d0d2d266d0d1d879d,0xa0b1eda1dada5da818f2d4a5d04d8ba0,0xa13d04d8891d091755a6d62d15da10bd,0x6d56d7956d796e634d18833d123d5dad,0x5d56d794966b6b92d45d61d45d56d795,0xd22d9bd0d22d90dc0dc0d5e7888863d4,0x4188854dc0dc0d63d22d4976bd1d2ec0,0x8b0a2d5d294d10927184d8976d249162,0x3a20a28910e8920a8199b20d3b150d25,0x9886b54d589244d1933d1d2d253a71d1,0x89199b70d193a898988c4d3a86d89891,0xd0408cb02d3a898973d194989a2d3a1e,0x90c90c9016d0805d09075980490b66f4,0x8b2d59072d590e802e396a089be0d0c,0x3926d6a4b5b4b64d593939e1d085be2d,0x981d592e396a60deb5939398825d5939,0x5b4b74d593939f1d6a493]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_x_8 := toC16 s12_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_8 : 13 = s12_d_8.length := by decide +kernel
def s12_d_9 : List (List Nat) := decSt W_tab 289 [0x68099514f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_9 : LevelNA s12_T 9 s12_d_9 := levelStepA_fast (nl := 13) (nx := s12_x_8) (decHints s12_P 27 [0x9a0d68850d790d74e4968aa6ea674949,0x8888d0d7494]) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 10 := lowSearchA s12_B s12_l_9 (by decide +kernel)

def s13_T : Nat := 3327647950551526958
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceDA := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32]
def s13_QM : List Nat := [1,16,64,128]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := decSt W_tab 289 [0x28fea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelNA s13_T 3 s13_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 4 := lowSearchA s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 9996454856698268346
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SlicePropA s14_R s14_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceDA := [(3689348814741910323,4,[0,2,3]),(17361641481138401520,4,[0,1,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[[]],[1,3,4,5,7,9,11,15],[0,2,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,128,512,2048,32768]
def s14_QM : List Nat := [1,4,64,256,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 2 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_4 : List (List Nat) := decSt W_tab 289 [0x172df54,0x2e47734]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 2 = s14_d_4.length := by decide +kernel
def s14_d_5 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 2) (nx := s14_x_4) (decHints s14_P 8 [0x38088000]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 6 := lowSearchA s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 12153715293875252138
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (3689348814741910323,6,[0,2,3,4]) := mkSliceA (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceDA := [(3689348814741910323,6,[0,2,3,4])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[8,9,11,13,17,27,29],[0,10,12,16,24,25])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [256,512,2048,8192,131072,134217728,536870912]
def s15_QM : List Nat := [1,1024,4096,65536,16777216,33554432]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 63 7 6 64 69810262081 4398046511103 s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_6 : List (List Nat) := decSt W_tab 289 [0x68099514f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 2 [0xce0]) s15_cfg (LevelNA_nil s15_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 7 := lowSearchA s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 9277275317393653951
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceDA := [(14757395258967641292,4,[0,2,3])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[0,1,2,3,4,5,7,15],[6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [1,2,4,8,16,32,128,32768]
def s16_QM : List Nat := [64,256,512,1024,2048,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelNA s16_T 4 s16_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelNA_nil s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 5 := lowSearchA s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 1953184666628070171
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceDA := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [1,2,8,16]
def s17_QM : List Nat := [4,32,64,128]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 0 15 4 4 16 4369 65535 s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3,4]]
def s17_d_3 : List (List Nat) := decSt W_tab 289 [0x324ee,0x3d870,0x28ff3,0x2922d,0x3d871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelNA s17_T 3 s17_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelNA_nil s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 5 = s17_d_3.length := by decide +kernel
def s17_d_4 : List (List Nat) := decSt W_tab 289 [0x28fea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelNA s17_T 4 s17_d_4 := levelStepA_fast (nl := 5) (nx := s17_x_3) (decHints s17_P 5 [0x88880]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 5 := lowSearchA s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 121317566121443759
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceDA := [(3689348814741910323,5,[0,2,3])]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[],[0,1,2,3,5,7,8],[4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [1,2,4,8,32,128,256]
def s18_QM : List Nat := [16,64,512,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelNA s18_T 5 s18_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelNA_nil s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 6 := lowSearchA s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 10006869589752777439
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SlicePropA s19_R s19_T (3689348814741910323,5,[0,3,2]) := mkSliceA (w := 0) s19_B s17_B s17_L (by decide +kernel)
def s19_Z : List SliceDA := [(3689348814741910323,5,[0,3,2])]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[],[0,1,2,3,4,6,7,9,11,15],[5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [1,2,4,8,16,64,128,512,2048,32768]
def s19_QM : List Nat := [32,256,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 1 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelNA s19_T 5 s19_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x6e0]) s19_cfg (LevelNA_nil s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 6 := lowSearchA s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 12153993474612111531
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SlicePropA s20_R s20_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[],[0,1,3,5,7,11,13,15],[2,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [1,2,8,32,128,2048,8192,32768]
def s20_QM : List Nat := [4,16,64,256,512,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelNA s20_T 4 s20_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelNA_nil s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 5 := lowSearchA s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 12154033417807973631
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,16,20),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOKA s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SlicePropA s21_R s21_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SlicePropA s21_R s21_T (3689292520605548544,4,[0,2,3]) := mkSliceA (w := 16) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SlicePropA s21_R s21_T (3689348814741910323,5,[0,2,4,3]) := mkSliceA (w := 0) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SlicePropA s21_R s21_T (6148914691236517205,6,[1,2,3,4]) := mkSliceA (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SlicePropA s21_R s21_T (3472328296227680304,4,[0,4,3]) := mkSliceA (w := 4) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SlicePropA s21_R s21_T (18374966859414961920,5,[0,1,2,4]) := mkSliceA (w := 8) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SlicePropA s21_R s21_T (1085102592571150095,6,[1,0,4,3]) := mkSliceA (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SlicePropA s21_R s21_T (18446462603027742720,5,[0,1,2,3]) := mkSliceA (w := 16) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SlicePropA s21_R s21_T (1085086035472220160,4,[0,1,3]) := mkSliceA (w := 16) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SlicePropA s21_R s21_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceDA := [(17294086455919964160,4,[0,1,4]),(3689292520605548544,4,[0,2,3]),(3689348814741910323,5,[0,2,4,3]),(6148914691236517205,6,[1,2,3,4]),(3472328296227680304,4,[0,4,3]),(18374966859414961920,5,[0,1,2,4]),(1085102592571150095,6,[1,0,4,3]),(18446462603027742720,5,[0,1,2,3]),(1085086035472220160,4,[0,1,3]),(17361641481138401520,6,[0,1,3,4])]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SlicePropA s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,0,2)]),(4,[]),(5,[]),(3,[]),(3,[(2,0,0)]),(3,[(2,2,0)]),(6,[(2,3,0)]),(7,[]),(3,[(2,3,0)]),(8,[]),(6,[]),(9,[])]
def s21_t : TabsA := (s21_C.map (mkCutA s21_Z),[[]],[2,4,5,14,16,19,21,27,29],[12,13,18,20,24,25,26])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsPA s21_R s21_T s21_t := mkTabsPA (cutsGoodA s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,16,32,16384,65536,524288,2097152,134217728,536870912]
def s21_QM : List Nat := [4096,8192,262144,1048576,16777216,33554432,67108864]
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfgA s21_R s21_T s21_E s21_t 15 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 := mkDagCfgA s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[6,1,13,2,5,10,0,15,17,4,16,8,3,7,9,11],[12,14,18,19]]
def s21_d_5 : List (List Nat) := decSt W_tab 289 [0x6820d76db,0x682246405,0x343ea91c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelNA s21_T 5 s21_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s21_P 1 [6]) s21_cfg (LevelNA_nil s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 3 = s21_d_5.length := by decide +kernel
def s21_d_6 : List (List Nat) := decSt W_tab 289 [0x6979e475f,0x7573fc7899e,0x680995392,0x6820ae938,0x1a2ae13b8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelNA s21_T 6 s21_d_6 := levelStepA_fast (nl := 3) (nx := s21_x_5) (decHints s21_P 35 [0x670b07b639db1719801138180b30b181,0x3b9b13b01155fb]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_6 : 5 = s21_d_6.length := by decide +kernel
def s21_d_7 : List (List Nat) := decSt W_tab 289 [0x68099514f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelNA s21_T 7 s21_d_7 := levelStepA_fast (nl := 5) (nx := s21_x_6) (decHints s21_P 24 [0x7b5bb422db30841b2e2537438226e0]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowNA s21_R s21_T 8 := lowSearchA s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 10068795029536345019
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOKA s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SlicePropA s22_R s22_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SlicePropA s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : TabsA := (s22_C.map (mkCutA s22_Z),[],[0,1,3,4,5,7,8,9,11,15],[2,6,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsPA s22_R s22_T s22_t := mkTabsPA (cutsGoodA s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [1,2,8,16,32,128,256,512,2048,32768]
def s22_QM : List Nat := [4,64,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfgA s22_R s22_T s22_E s22_t 1 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 := mkDagCfgA s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelNA s22_T 4 s22_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelNA_nil s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowNA s22_R s22_T 5 := lowSearchA s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 10303830221442158334
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOKA s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SlicePropA s23_R s23_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SlicePropA s23_R s23_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SlicePropA s23_R s23_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s23_B s13_B s13_L (by decide +kernel)
def s23_Z : List SliceDA := [(18374966859414961920,5,[0,1,2]),(6148914691236517205,4,[1,2,3]),(3689348814741910323,4,[0,2,3])]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SlicePropA s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,0)]),(1,[]),(0,[]),(0,[(2,1,0)]),(2,[])]
def s23_t : TabsA := (s23_C.map (mkCutA s23_Z),[[],[0]],[1,2,3,4,5,6,7,9,10,11,15],[0,8,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsPA s23_R s23_T s23_t := mkTabsPA (cutsGoodA s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,32768]
def s23_QM : List Nat := [1,256,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfgA s23_R s23_T s23_E s23_t 5 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 := mkDagCfgA s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,5,0,1,6,7,10,12,8,9,4,13,15,11,3,20],[14]]
def s23_d_3 : List (List Nat) := decSt W_tab 289 [0xdab2fa53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelNA s23_T 3 s23_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelNA_nil s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_3 : 1 = s23_d_3.length := by decide +kernel
def s23_d_4 : List (List Nat) := decSt W_tab 289 [0xdadf92a6,0x154fc0cb7,0x3111213,0x37642da23,0x2e4777d,0x36afa0d7,0x172ebb7,0x176b575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelNA s23_T 4 s23_d_4 := levelStepA_fast (nl := 1) (nx := s23_x_3) (decHints s23_P 4 [0x8121]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 8 = s23_d_4.length := by decide +kernel
def s23_d_5 : List (List Nat) := decSt W_tab 289 [0x1a3564af2,0x27a7b4e03,0x3110fd0,0x172e18e,0x1a2ae13b4,0x17427d2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelNA s23_T 5 s23_d_5 := levelStepA_fast (nl := 8) (nx := s23_x_4) (decHints s23_P 23 [0x2779022606987b0588850b6b1813]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 6 = s23_d_5.length := by decide +kernel
def s23_d_6 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelNA s23_T 6 s23_d_6 := levelStepA_fast (nl := 6) (nx := s23_x_5) (decHints s23_P 21 [0x882b29bb30500070b004313]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowNA s23_R s23_T 7 := lowSearchA s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 166072770328658510
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOKA s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SlicePropA s24_R s24_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SlicePropA s24_R s24_T (71777214294589695,4,[1,0,2]) := mkSliceA (w := 0) s24_B s13_B s13_L (by decide +kernel)
def s24_Z : List SliceDA := [(1085102592571150095,4,[0,1,3]),(71777214294589695,4,[1,0,2])]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SlicePropA s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s24_t : TabsA := (s24_C.map (mkCutA s24_Z),[[0,2],[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsPA s24_R s24_T s24_t := mkTabsPA (cutsGoodA s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,64,512]
def s24_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfgA s24_R s24_T s24_E s24_t 2 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 := mkDagCfgA s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3]]
def s24_d_4 : List (List Nat) := decSt W_tab 289 [0x172e18e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelNA s24_T 4 s24_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelNA_nil s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 1 = s24_d_4.length := by decide +kernel
def s24_d_5 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelNA s24_T 5 s24_d_5 := levelStepA_fast (nl := 1) (nx := s24_x_4) (decHints s24_P 6 [0x808880]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowNA s24_R s24_T 6 := lowSearchA s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 646276407923050744
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOKA s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SlicePropA s25_R s25_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s25_B s13_B s13_L (by decide +kernel)
def s25_Z : List SliceDA := [(12297829382473034410,4,[1,2,3])]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SlicePropA s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : TabsA := (s25_C.map (mkCutA s25_Z),[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsPA s25_R s25_T s25_t := mkTabsPA (cutsGoodA s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,16,32,64,128,2048]
def s25_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfgA s25_R s25_T s25_E s25_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 := mkDagCfgA s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelNA s25_T 4 s25_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelNA_nil s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowNA s25_R s25_T 5 := lowSearchA s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 12609145457021333244
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOKA s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SlicePropA s26_R s26_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SlicePropA s26_R s26_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceDA := [(6148914691236517205,4,[1,2,3]),(3689348814741910323,4,[0,2,3])]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SlicePropA s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s26_t : TabsA := (s26_C.map (mkCutA s26_Z),[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsPA s26_R s26_T s26_t := mkTabsPA (cutsGoodA s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s26_QM : List Nat := [1,2,256,4096,16384]
def s26_C16 := toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfgA s26_R s26_T s26_E s26_t 2 31 11 5 32 1162219258676257 36028797018963967 s26_PM s26_QM s26_C16 := mkDagCfgA s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,2,1,3,4]]
def s26_d_4 : List (List Nat) := decSt W_tab 289 [0x19a6009,0x17427d2,0x2e47734]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelNA s26_T 4 s26_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelNA_nil s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_n_4 : 3 = s26_d_4.length := by decide +kernel
def s26_d_5 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelNA s26_T 5 s26_d_5 := levelStepA_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 6 [0x838010]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowNA s26_R s26_T 6 := lowSearchA s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 9271996480463093676
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOKA s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SlicePropA s27_R s27_T (18446462603027742720,8,[0,1,2,3]) := mkSliceA (w := 16) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SlicePropA s27_R s27_T (14699973487531969536,4,[0,2,4]) := mkSliceA (w := 10) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SlicePropA s27_R s27_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SlicePropA s27_R s27_T (3472328296227680304,4,[0,3,4]) := mkSliceA (w := 4) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SlicePropA s27_R s27_T (93823560602965,4,[3,1,2]) := mkSliceA (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SlicePropA s27_R s27_T (18374966859414961920,5,[0,1,2,4]) := mkSliceA (w := 8) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SlicePropA s27_R s27_T (1095216660735,4,[0,1,2]) := mkSliceA (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SlicePropA s27_R s27_T (2459565876494606882,4,[2,3,4]) := mkSliceA (w := 1) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SlicePropA s27_R s27_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SlicePropA s27_R s27_T (14757170082422194176,4,[0,2,3]) := mkSliceA (w := 18) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SlicePropA s27_R s27_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SlicePropA s27_R s27_T (12297641735351828480,5,[1,2,3]) := mkSliceA (w := 17) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SlicePropA s27_R s27_T (12297829382473034410,7,[1,2,3,4]) := mkSliceA (w := 1) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SlicePropA s27_R s27_T (361700864190383365,4,[1,3,4]) := mkSliceA (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SlicePropA s27_R s27_T (6148914691236517205,6,[1,3,2,4]) := mkSliceA (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SlicePropA s27_R s27_T (3689348814741910323,5,[0,2,3,4]) := mkSliceA (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SlicePropA s27_R s27_T (281470681808895,6,[0,3,1,2]) := mkSliceA (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_17 : SlicePropA s27_R s27_T (71776119077928960,4,[0,1,2]) := mkSliceA (w := 16) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_18 : SlicePropA s27_R s27_T (723401728380766730,4,[1,3,4]) := mkSliceA (w := 1) s27_B s13_B s13_L (by decide +kernel)
def s27_Z : List SliceDA := [(18446462603027742720,8,[0,1,2,3]),(14699973487531969536,4,[0,2,4]),(17294086455919964160,4,[0,1,4]),(3472328296227680304,4,[0,3,4]),(93823560602965,4,[3,1,2]),(18374966859414961920,5,[0,1,2,4]),(1095216660735,4,[0,1,2]),(2459565876494606882,4,[2,3,4]),(14757395258967641292,5,[0,2,3,4]),(14757170082422194176,4,[0,2,3]),(17361641481138401520,6,[0,1,3,4]),(12297641735351828480,5,[1,2,3]),(12297829382473034410,7,[1,2,3,4]),(361700864190383365,4,[1,3,4]),(6148914691236517205,6,[1,3,2,4]),(3689348814741910323,5,[0,2,3,4]),(281470681808895,6,[0,3,1,2]),(71776119077928960,4,[0,1,2]),(723401728380766730,4,[1,3,4])]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SlicePropA s27_R s27_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_18
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(0,1,2),(1,5,3),(2,6,0)]),(1,[]),(2,[]),(0,[(0,0,2),(0,1,2),(1,5,3)]),(3,[]),(0,[(0,1,2),(1,4,3),(2,5,0)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[(2,2,0)]),(13,[]),(0,[(0,0,2),(1,4,1),(0,1,2)]),(12,[(0,2,3)]),(12,[(2,0,0)]),(0,[(0,0,2),(2,3,0)]),(0,[(0,0,2),(0,1,2),(1,1,3)]),(0,[(0,0,2),(0,1,2),(2,4,0)]),(12,[]),(0,[(0,0,2),(0,1,2),(2,5,0)]),(0,[(0,0,2),(0,1,2),(2,1,0)]),(0,[(0,0,2),(0,1,2)]),(0,[(0,0,2),(0,1,2),(2,3,0)]),(0,[(0,0,2),(1,1,3),(0,2,5)]),(10,[(2,0,0)]),(14,[(2,0,0)]),(14,[]),(0,[(0,0,2),(2,4,0),(2,1,0)]),(0,[(0,0,2),(2,4,0),(2,2,0)]),(0,[(0,0,2),(2,4,0)]),(0,[(0,0,2),(2,4,0),(2,3,0)]),(14,[(2,1,0)]),(0,[(0,0,2),(2,1,0),(1,5,2)]),(0,[(0,0,2),(2,1,0),(2,2,0)]),(0,[(0,0,2),(2,1,0)]),(0,[(0,0,2),(2,1,0),(2,3,0)]),(0,[(0,0,2),(2,2,0),(2,3,0)]),(0,[(0,1,2),(1,4,3)]),(15,[]),(0,[(0,1,2),(1,4,3),(2,0,0)]),(0,[(0,1,2),(1,4,3),(2,1,0)]),(0,[(0,1,2),(1,4,3),(2,2,0)]),(0,[(0,1,2),(1,1,3),(1,2,3)]),(0,[(0,1,2),(1,2,3),(0,0,5)]),(0,[]),(16,[]),(0,[(2,0,0),(2,3,0)]),(0,[(2,1,0),(2,3,0)]),(0,[(2,2,0),(2,3,0)]),(17,[]),(0,[(1,1,2),(0,0,4),(2,3,0)]),(16,[(1,2,1)]),(0,[(2,3,0),(0,4,1)]),(12,[(1,0,2),(0,2,3)]),(0,[(2,1,0),(1,4,3)]),(12,[(1,0,2),(0,4,3)]),(16,[(2,3,0)]),(0,[(1,2,3),(0,0,4),(2,1,0)]),(0,[(1,2,3),(0,0,4),(2,3,0)]),(0,[(2,3,0),(0,4,2)]),(16,[(2,2,0)]),(12,[(0,2,3),(2,0,0)]),(12,[(0,2,3),(2,1,0)]),(12,[(0,2,3),(2,4,0)]),(12,[(0,2,3),(2,2,0)]),(0,[(2,1,0)]),(0,[(2,2,0)]),(12,[(2,0,0),(2,1,0)]),(0,[(2,0,0),(2,1,0),(2,2,0)]),(0,[(2,0,0),(2,1,0)]),(0,[(2,0,0),(2,1,0),(2,3,0)]),(12,[(2,0,0),(2,2,0)]),(12,[(2,1,0),(2,2,0)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,0,0),(2,2,0),(2,3,0)]),(18,[]),(0,[(2,1,0),(1,4,2),(0,0,5)]),(0,[(2,1,0),(2,2,0),(1,5,0)]),(0,[(2,1,0),(2,2,0)]),(0,[(2,1,0),(2,2,0),(2,3,0)]),(0,[(2,2,0),(1,4,3),(0,1,5)]),(0,[(2,2,0),(1,4,0),(2,3,0)]),(0,[(2,3,0),(0,4,2),(1,5,1)]),(0,[(0,0,1),(1,4,3)]),(0,[(0,0,1),(2,1,0)]),(12,[(2,1,0)]),(0,[(0,0,1),(2,2,0)]),(0,[(0,0,1),(2,3,0)]),(0,[(0,0,2),(1,4,3)]),(0,[(0,0,2),(2,2,0)]),(0,[(0,0,2),(1,4,1)]),(0,[(0,0,2)]),(0,[(0,0,2),(0,1,3)]),(0,[(0,0,2),(1,1,3)]),(0,[(0,0,2),(0,2,3)]),(0,[(0,0,3),(2,1,0)]),(0,[(0,0,3),(2,2,0)]),(0,[(0,1,2),(1,1,3)]),(0,[(0,1,2),(1,2,3)]),(0,[(0,1,2),(2,0,0)]),(0,[(0,1,2),(2,4,0)]),(0,[(0,1,2),(2,1,0)]),(0,[(0,1,2),(2,2,0)]),(0,[(0,1,2)]),(0,[(0,1,2),(2,3,0)]),(0,[(2,3,0)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,2),(0,1,3)]),(12,[(1,0,1)]),(0,[(1,1,2),(2,0,0)]),(0,[(1,1,2),(2,3,0)]),(0,[(0,1,3),(2,0,0)]),(0,[(0,1,3),(2,1,0)]),(0,[(0,1,3),(2,2,0)]),(0,[(1,1,3),(1,2,3)]),(0,[(1,1,3),(0,2,4)]),(0,[(1,1,3)]),(12,[(1,0,2)]),(0,[(1,1,3),(2,0,0)]),(0,[(1,1,3),(2,2,0)]),(0,[(1,1,3),(2,3,0)]),(0,[(0,2,3),(2,0,0)]),(0,[(0,2,3),(2,1,0)]),(0,[(0,2,3),(2,2,0)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(0,1,4)]),(12,[(1,1,2)]),(0,[(1,2,3),(2,0,0)]),(0,[(1,2,3),(2,1,0)]),(0,[(1,2,3),(2,3,0)]),(0,[(2,1,0),(1,4,2)]),(0,[(2,2,0),(1,4,3)]),(0,[(2,2,0),(1,4,0)]),(0,[(2,2,0),(1,4,1)]),(0,[(2,3,0),(0,4,0)]),(0,[(0,0,1)]),(0,[(0,0,3)]),(0,[(1,1,2)]),(0,[(0,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,0,0)])]
def s27_t : TabsA := (s27_C.map (mkCutA s27_Z),[[]],[2,3,5,8,9,10,11,12,13,15,18,19,21,23,31],[0,1,4,6,14,16,17,20,22,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsPA s27_R s27_T s27_t := mkTabsPA (cutsGoodA s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,256,512,1024,2048,4096,8192,32768,262144,524288,2097152,8388608,2147483648]
def s27_QM : List Nat := [1,2,16,64,16384,65536,131072,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfgA s27_R s27_T s27_E s27_t 146 32767 15 15 32768 (ofL [35185445863425,35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,35184372088831]) s27_PM s27_QM s27_C16 := mkDagCfgA s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[2,1,12,15,7,4,30,42,10,9,6,22,8,49,13,48],[11,14,35,109,28,29,70,18,41,69,50,79,51,52,53,19],[147,148,149,3,163,146,150,151,152,161,82,153,157,159,160,162],[165,25,38,95,154,156,158,17,73,155,164,182,210,60,64,89],[166,167,168,169,174,181,185,187,190,192,194,195,196,197,201,207],[208,220,221,222,232,243,249,250,251,259,260,261,71,276,77,282],[107,171,172,175,176,177,180,183,184,186,191,199,202,203,204,205],[212,213,217,218,233,234,239,240,244,248,252,254,257,258,262,263],[265,266,270,272,274,278,120,5,170,173,178,179,188,189,193,198],[200,206,211,216,219,227,228,229,231,235,238,55,241,242,245,247],[253,255,256,65,66,264,268,269,273,275,75,76,280,283,284,285],[286,93,0,209,214,215,223,225,226,230,237,57,67,271,277,279],[281,287,144,33,236,246,267,288,289,290,136,145,20,26,224,56],[58,63,68,101,108,112,291,292,294,295,296,304,305,306,308,123],[310,311,312,313,314,316,317,321,130,326,327,336,337,338,339,341],[342,345,350,351,353,360,363,364,367,368,369,370,371,372,373,380],[389,392,393,141,34,39,74,78,83,84,91,92,97,118,293,297],[298,299,300,301,302,303,121,122,307,309,126,315,318,319,320,322],[323,324,325,132,328,330,331,334,335,340,344,346,347,349,352,355],[356,357,359,361,362,365,366,374,375,376,377,378,379,381,382,385],[387,390,391,394,135,396,397,400,401,16,21,23,24,27,31,32],[36,37,40,43,44,45,46,47,54,59,61,62,72,80,81,85],[86,87,88,90,94,96,98,99,100,102,103,104,105,106,110,111],[113,114,115,116,117,119,124,125,127,128,129,131,133,329,332,333],[343,348,354,358,383,384,134,386,388,395,137,398,399,402,403,138],[404,405,406,407,408,409,410,139,140,142,143]]
def s27_d_3 : List (List Nat) := decSt W_tab 289 [0x2e0dc82d,0x1879217e,0x18835386,0x13275f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelNA s27_T 3 s27_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelNA_nil s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_3 : 4 = s27_d_3.length := by decide +kernel
def s27_d_4 : List (List Nat) := decSt W_tab 289 [0x1a420f333,0x4c693aa0,0x1566b15da,0x1a2ae1750,0x18b8d451,0x18b8dd59,0x18886fbe,0x18886c60,0x1883536d,0x5c28d55,0x1a42898b9,0x1b5621f3d,0x4c41b8cc,0x4c41be64,0x4c444aea,0x5616319223,0x1742b6e,0x1a424d7ed,0x1597371d,0x15c663c9,0x1597cde0,0x1b9f47dbfd,0x1b9f520e05,0x1597395e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelNA s27_T 4 s27_d_4 := levelStepA_fast (nl := 4) (nx := s27_x_3) (decHints s27_P 15 [0x888aa8d8daa8da8d9aa8daa888da]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 24 = s27_d_4.length := by decide +kernel
def s27_d_5 : List (List Nat) := decSt W_tab 289 [0x1bb20615b8,0x5616318e86,0x1b57e2bfc,0x680a4cf86,0x6a32c405a,0x340ecc1605,0xf880f2b7b0,0x340ecacc5f,0xf880f16e0a,0x5616304603,0x6820b5596,0x2befdc0780,0xb449df0a86,0x2c79f9cbe0,0x683856e38,0x1bb1fbea76,0x6cd338245a,0x18886fb3,0x6979d0a34,0x6979d06d6,0x561631954c,0x561640d750,0x4c41b8c1,0x7692011a6c,0x1b5622271,0x1b5621f13,0x1b56c5109,0x1a42898a0,0x18612f278f,0x680a4dba9,0x683857a6f,0x68381ad51,0x68f041407,0x683f8243f,0x680d16a21,0x1bb1fa9b38,0x1bb1faa0d0,0x1b9f47df47,0x6cd336dab4,0x7d78abff22,0x1b644f290,0x1b562e371,0x7d1127890b,0x1b560e52b,0x1b5622b6f,0x185fb4b291,0x185fb4a647,0x1b5900025,0x185fbb034a,0x1b5687c07,0x1a2b4743a,0x185fbb0329,0xfa20cb9635,0x1a424c6fe,0x185fb54c17,0x185fce1d93,0x680c88ac5,0x680aeff07,0x6821f4e69,0x6838fa12d,0x6809951d3,0x680c87e7f,0x6b74cc2a3,0x68099e896,0x68ab09cc5,0x6840625a9,0x2befdab83d,0x2bdd27f8ee,0x2c79f87c9d,0x2bdd27f9b4,0x6820af395,0x1be8a66390,0x69921bda0,0x1be8a66c98,0x1bb1faa43b,0x1bb1fa9d7f,0x1b9f520dec,0x680995414,0x1d8a68bdf78,0x1edc24e509c,0x5616304609,0x5616304843,0x5616318e87,0x5617a1dde9,0x612f0c7f0642,0x1a2ae13ed,0x7d78ac0827,0x1b56222fa,0x1d8a6844f4c,0x6820b559c,0x68287ce16,0x683f81d7a,0x75092bd9ac,0x1bb1faa796,0x1bb1fbedda,0x1b9f47e60d,0x185fb4ad1f,0x1bb1fe7154,0x1b9f4a6987,0x1ba0babc4b,0x1b9f47dcab,0x343eab4f0,0x6cd336e17a,0x6cd33827be,0x6cd4a87720,0x6cd33aab38,0x74f226efff,0x74f39885a5,0x1b5617fd4,0x185fb4ad0d,0x185fc2a8d0,0x1b570218d,0x1a2bc19c0,0x185fc2a8af,0x1a42c6c84,0x186132fb73,0x185fce1d99,0x186127a98b,0x1894eed5a8,0x1b561082a,0x19641b7c13,0xff143c341e,0x1864098e8e,0x346cc9c21,0x1b5b8c606,0x1a702d93e,0x186409682d,0x1a47510fd,0x187deb25b7,0x681814ff1,0x69352790b,0x684062c6f,0x682ae13e1,0x682d07cbc,0x68246d048,0x6809df189,0x6e55425a4,0x6809e30c4,0x12e19f26b2f,0x682f56911,0x68416b817,0x684072dd3,0x6837e904f,0x6820e8268]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelNA s27_T 5 s27_d_5 := levelStepA_fast (nl := 24) (nx := s27_x_4) (decHints s27_P 85 [0xd0888fa0eaa8d08080baaa09a08a0da1,0xde0d08888e0dba1b8a83bfaba30d1b00,0xd8821d00eba0b00d60d7bc0d50d8b800,0xdf5dd0db1d58830d8fbfafbea8821d80,0xbca1b03bbb1bdaf5df5d880b40da1]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 144 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := decSt W_tab 289 [0xf07625b12d,0x1f43ebe92a99,0x1edc2510c4c,0x1edc3c15bb0,0x1b840aebe7f2,0x758d167692a,0x75a7131090e,0x680b6aa2e,0x7574e2bebef,0x340ecac6b9,0x771284874ee,0x1edc3c8d1cb,0x75a799d5d89,0x1f43ebe92a72,0x1edc250e045,0x1edc3c12fa9,0x1b840aebbbeb,0x757316c18c1,0x758d135b543,0x75a70ff5527,0x7574e2bf2b4,0x680b6aa31,0x7572d30fd92,0x7574f5f0cdd,0x7572dec28de,0x1edc26a57b6,0x7572d30d72e,0x7572d14cde0,0x7574e2bef52,0x758edf58bd4,0x789850e753b,0x340ecac6bc,0xf880f16867,0x789850d2b95,0x6a601612c,0x1edc24e5728,0x758ce58eb86,0x781661e66b6,0x6a602b075,0x771283e49ac,0x6979d0a29,0x1b5622266,0x6809aa0a6,0x6809a9d48,0x680a4cf3e,0x7572e8f4f05,0x683856e04,0x7572e493167,0x1edc24e7a27,0x7572d14f407,0x758ce806d65,0x680d1647e,0x1bb1fa9b2d,0x6cd336d511,0x771283cfa6e,0x771283d0006,0x7572d41687b,0x85dad3335606,0x7d11278368,0x1b560d328,0x1edc24e53c3,0x1b560d8c0,0x1b5621f04,0x1a2ae1737,0x185fb4a626,0x7572d14da03,0x680996360,0x6809aa9a4,0x7572d14da07,0x6820af906,0x7572d14cdbd,0x758ce551681,0x680c87e5a,0x7572d1b2ac0,0x680a0fa3c,0x7572d1b2a9f,0x68211499e,0x683819c62,0x7572d15738d,0x7572d2e4509,0x758cf107016,0x758eb14ed12,0x757df7b3d34,0x1f43ebe92a87,0x1edc250f7fa,0x1edc3c1475e,0x7573186dc16,0x758d1507898,0x75a711a187c,0x3199c5e9f97f,0xcb8763506345,0x3235b184a9df,0x758ce58e857,0x2befdab834,0x781661d1773,0x2c79f87c94,0x6a6016132,0x6a601636c,0x6a602a9b0,0x6820ae96c,0x6809aa0c7,0x1f43ebe93135,0x7ada70e68b99,0x69921bd97,0x1bb1faa432,0x771283d0371,0x771283cfcb5,0x6809aa0b5,0x772c807e633,0x612f0c7f0ccb,0x612f1f31c56f,0x5616304600,0x85dad3335f0b,0x8d305d9b5bd0,0x1edc24e572e,0x1edc24e5072,0x1edc2588268,0x1edc3c8d1cc,0x1d8a68bdf5f,0x1b840af35e0e,0x758ce58f24c,0x6820aea24,0x758ce515810,0x758d9d3bec6,0x75a799d5eaa,0x758cecba1be,0x6820b5593,0x1b560d349,0x6809988a1,0x6820b1e47,0x75759ad4a80,0x757c2b3c122,0x1edeee6a4a4,0x20afe7b5195,0x75759ad2adc,0x78b26486482,0x771283d2670,0x1edc24e7a2d,0x1edc3f053ab,0x7572eb6d7a9,0x758ce80742b,0x75aa636fb69,0x1f43ebe92ad5,0x75092bd9a3,0x772df0b8cfa,0x7572d4b9720,0x1f2d41955ad4,0x1f2d2ee29b85,0x1bb1fa9b33,0x1bb1fa9d6d,0x1bb1fbe3b1,0x1b9f47dbe4,0x185fb4a2f6,0x1f985f6b5cc8,0x6cd336d517,0x6cd336d751,0x6cd3381d95,0x6cd4a86cf7,0x771283d06cc,0x771283e4d10,0x77129ae9c72,0x7572d14d495,0x7712840d08a,0x757f0bdad42,0x772c834780e,0x1edc27ae909,0x1edc27aeb43,0x7572d416f41,0x75900a99a87,0x7572d175825,0x75760e2817f,0x75900ac1e01,0x1b560d337,0x68099744f,0x6820b09f5,0x2102a42f0875,0x2102917c4926,0x74f226e39c,0x74f226e5d6,0x74f3987b7c,0x772c806a34d,0x772c97838f3,0x8da53a29b981,0x1edc331274f,0x85dad333560c,0x85dad3349e8a,0x1b560d3b1,0x1edc24f1830,0x8d305d9a0c90,0x8d305d9a0eca,0x1edc24e5a89,0x1b560df86,0x1edc24e5a8c,0x1b56225ca,0x1a2ae1dfd,0x1edc24e5a8d,0x185fb4acec,0x11fdf2da04ed7,0x185fb4a2e4,0x1edc3c12d67,0x1d8a6843afa,0x1edf7888324,0x11fdf2da0511a,0x185fb73087,0x1edc250de06,0x1b564a944,0x1a2b0a177,0x185fb73066,0x11a5f05d345f4,0x1d8a6843e5d,0x1b5626623,0x1edec074e60,0x11a5f05d48e7b,0x1a420f43b,0x186127832a,0x185fce1d90,0x7572d14d483,0x7572e931f85,0x758ce5cbc07,0x7572d22d039,0x7572d22d046,0x7572d22d024,0x680a89fc2,0x7572d22d025,0x68218ef24,0x758ce5cbf6a,0x7572e9322e9,0x6838941e8,0x7572d2e450f,0x758ce5cc0f8,0x758eb14f3d8,0x758ce5cc0e4,0x7d0fd25ae2d,0x7572e87d101,0x75a70fcc8a5,0x757316a050a,0x757624efd1e,0x68099865f,0x758317ba389,0x794e5049302]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelNA s27_T 6 s27_d_6_0 := levelStepA_fast (nl := 144) (nx := s27_x_5) (decHints s27_P 985 [0x988b18196b181919884b8182b8129829,0x1da411da8a1169da7b182b8129418292,0xf0d9a312f8aa339a03319193b84b0ab,0xd02b030d292b0fa298fa0099ea2aa2eb,0x11d8035305319830d2b00c0d0e2b000,0xd1919350d0baba1933840d00ba7ad0d0,0xd4ad00821d0ca4ad04ad000810dba60,0x21d1e388885bca010dab40d88db1b9af,0xd3d19324b80d31919219822f8b3d324b,0x942f26d19b3d2a3d19197b192191932f,0x3395ad88c3d25adea995ad03bc1d0eb1,0x2b0f3d08d1d00ca010d052f03e3d3032,0x1d0b0be3d29d1d321d2b0004d292970d,0x6d295b2b002946d29f1d0e1d2b08ebb,0x6d30d89b8ba3d12d024d29856d29299b,0x92b02b3b02d2b0076d09b0884b56d294,0xc1d9b0886d7a1b42d29298b16d295b2,0xf854d5656d19d944db3d7bfb04b24d2b,0x6c3d998cdd24d872f0b54d2602dc962,0x2d1944d266d72d26d012d296dcdd864d,0x92f5b54d2532d3b51922d72d5b8d82f8,0x3b74d020ab00ddd4b64d0582dddd52d8,0x50d00a4e0d00a40da6da962d3686da2f,0xc8d402984d494d8184d40f5d60d4b00a,0x3c2f1519715b2fb6d3197c8d0b4d8d81,0xb181931819193b1b81b6d704d2f05370,0xca0dae2f515b4d51552b470d1a4d10d8,0x3a2d580de8d490bb4d0b2d0892d10c6d,0xaf8d491d3bc6d0a81db4df2f15331133,0x2dc4d0c2db1d8888809d0a79a4dbb6b8,0xe6d1d6da3dbba2d93d49596b84d09d0c,0xb549192a4bf6dc1d49ab7b94d16d5900,0xa36d5a29d4a26dc9dd3d844937849332,0xb813b112929498c9d717d00e49d0d496,0x3b1b296903f813b61818b15d96157b12,0xd492d8cb7e3d27d19b4d37d45527d455,0x7d00b1bf4d408182be4d431d111888e4,0x157d4008ad4140b81b47d4b2df3dd9d3,0x11b15d59104d298815d59690b39d77d8,0xd7be4d4b81f2d590451d00be2d59008b,0x5d9615582b8129418296b857d6987bf4,0x5d26927dc9299ad6933f813b610423f1,0x84b8187d204161d1525d21552987dc92,0x4d292b039d40a14d0ac2de1d87d9925d,0xfbe4d835d46d9b040af1d02b035d2b0c,0x981b45d069f4d02dc7d298845d169b7d,0xaad692a65d692a0b55d596947d49d5b2,0x975d197d11112d791411792a0b13d469,0xd7d1a111a8885d66dd7d05d49d2d75d4,0xcb45d81e7da5d32db7d8aba7d1122d1b,0xd4152d8b114abb55d59142df7d8961d8,0xb51d001ba5dc7d9b034d49d76d4abb13,0xa9b33d400e90c5d5a9b23d59067d08d8,0xd18dd997dc9649c5d1165d7911162d15,0x98edd13d843f53d531945d54d43dd9a7,0x53d099374dfdd33d838da9edd53d13b1,0x2d75d3a379d992a869d992a65d339fdd,0x48d82d95d0953f48d519685d5d7d57]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := decSt W_tab 289 [0x6818145c8,0x7573169b604,0x1912cf8e205,0x758d1332c24,0x680f1443b,0x79004376e1d,0x75731698fa3,0x6865faea2,0x7d0fd2831a7,0x68099bb6d,0x683d1e661,0x787e82801be,0x6811265b4,0x12e19efdd8c,0x7574b4b4d2d,0x77ae9db1db6,0x6809b129d,0x68099e1cf,0x6820b70b0,0x758ced99fc8,0x684062246,0x682ae09b8,0x6820bb6ae,0x758cf143f76,0x682d07293]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelNA s27_T 6 s27_d_6_1 := levelStepA_fast (nl := 144) (nx := s27_x_5) (decHints s27_P 145 [0xb61d151959157e7d43d89d8b1518d215,0xedb5d20d858d63f73d43d219a5d41d9,0x38d0201ed4370b4378d10ed53d81573d,0xc5d3251d068d359031ed05370373f73d,0xb4309344093098b109331093309388d0,0x199d115b16a4a6da9494988d13b6a912,0x3b60083f81d5d7b181405b19b69d096a,0x4b08b79d26a081496a494b078d]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := (s27_d_6_0 ++ s27_d_6_1)
theorem s27_l_6 : LevelNA s27_T 6 s27_d_6 := (LevelNA_append s27_l_6_0 s27_l_6_1)
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 265 = s27_d_6.length := by decide +kernel
def s27_d_7 : List (List Nat) := decSt W_tab 289 [0x845ec681063,0x866be6cd6a68f,0x1edc24e5089,0x7572d178621,0x7572e87d585,0x84969e4787428,0x758ce517207,0x7572d30d188,0x789850d25ef,0x7572e8f4ba0,0x84969e4a76c21,0x866be6cd6a668,0x1edc24e5062,0x84969e478481d,0x7572d175a1a,0x7572e87a97e,0x84969e4784821,0x758ce514600,0x7572d30d18b,0x789850d25f2,0x7572d14d0fd,0x6809aa09b,0x7572d14f3fc,0x771283cfa63,0x7572d4162d8,0x1b560d31d,0x68099515d,0x7572d14cd98,0x6809956f5,0x6809a9d39,0x7572d14cd9c,0x6820aec9b,0x7572db1892d,0x8499c3c6f5c8d,0x866be6cd6a67d,0x86893cf70541e,0x1edc24e5077,0x84969e4785fd2,0x7572d1771cf,0x7572e87c133,0x758ce515db5,0x7572d15dc87,0x8791446d77575,0x781678eb614,0x781661d176a,0x6a6016129,0x75759ae6db9,0x866be6cd6ad2b,0x771283d0368,0x772c807e62a,0x1edc24e5725,0x7572d14d103,0x7572d14ca47,0x7572d1efc3d,0x7572e8f4ba1,0x84969e47fea44,0x758ce58e823,0x68099517e,0x75759ad4a77,0x757c2b3c119,0x1edeee6a49b,0x75759ad1e79,0x75759ad20b3,0x78b26485a59,0x77129aebc09,0x771283d2667,0x1edc24e7a24,0x7572d14f402,0x7572d14cb28,0x7572d467e1c,0x7572eb6cd80,0x758ce806a02,0x866be6cd6a6cb,0x772df0b8cf1,0x7572d4b94dd,0x1f2d41955acb,0x1bb1fa9b2a,0x1f985f6b5cbf,0x6cd336d50e,0x771283cfa69,0x771283cfca3,0x771283e42e7,0x77129ae9249,0x7572d14ca6c,0x757f0bdad39,0x772c8347805,0x1edc27ae900,0x7572d4162de,0x8496a16d0927b,0x7572d416518,0x7572d14ca82,0x75760dff3dc,0x75900a9905e,0x68099516c,0x7572d15084b,0x2102a42f086c,0x74f226e393,0x772c80696ea,0x772c8069924,0x772c9782eca,0x85dad3335603,0x8d305d9a0c87,0x1b560d323,0x1edc24e5060,0x1b560d55d,0x1edc24e5063,0x1b5621ba1,0x1a2ae13d4,0x1edc24e5064,0x185fb4a2c3,0x7572d14d45e,0x680995dbb,0x7572d14d461,0x6809aa3ff,0x7572d14d462,0x6820af361,0x7572d14ca4d,0x7572d14ca5a,0x77fc6537ae9,0x7572e87a73c,0x758ce5143be,0x7572d175843,0x7572d1757f0,0x757624efcf9,0x7572d1757fd,0x77fc6537d2c,0x7572d1757db,0x6809d2779,0x7572d1757dc,0x6820d76db,0x7572d38770e,0x790043397f3,0x758ce514721,0x6809ae458,0x75756cdc835,0x7900434e07a,0x7572e87aaa0,0x6837dc99f,0x7572d14caa6,0x7572d2e4506,0x7572d14ca92,0x758ce5148a4,0x758ce5148af,0x758eb14e9af,0x758ce51489b,0x7d0fd25a404]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelNA s27_T 7 s27_d_7 := levelStepA_fast (nl := 265) (nx := s27_x_6) (decHints s27_P 2987 [0x3f448167959594da2942340939739666,0x98a3b1293b169da80e2959029298a399,0x97399a3b58971757397397ea2989a292,0x3f00d53339aa71d53e9303332a3ffa51,0x9a91996a4b0a92ed184ea1449696496b,0x39ab2b3b130d3096392e62ed8fa99bb3,0xb309741394e68b1c0d09096179597b12,0x93bb19393ed44816795959411d29425,0xe0d0e1938d0d0e1931930e19bb6b130d,0x29591292950d3d0d396096439611690d,0x9860d0e290b40d00e2b0699b2911d80e,0x89d91d93b5d97819cb509723967670d2,0xb228b2a0d8caf95b3960df99bf9d9519,0xbca333910d3a33a33a3e9303c0d32398,0xb1eb3bab08470d0a94496939649698d0,0xd667a821d99bb39e0d99a909999a96a5,0xa3d693d5b2b006d23939b1d29891d381,0x926d2b0d3d2b025b3050c3d666c3f888,0x3022b0d6933e3d03333963ed00036d66,0x3c3d3881d195b31990d31d2533d1d232,0xdf1d90deb198e1d1990deb198f3d198b,0x3a1d66d690d90d8802d1956d1946d390,0x4d0e1d060d3f42d555822d055195b292,0x886d6934d2b076d4ed0252d035051,0x993d29e3f02344d302269330333964ed,0x64d02976d022d54d2b04b2bd3d00e2,0x46d31e6391e641d0b8d2982d08874d2b,0xa6d396b9d74d29bb3bb3b9d293b32dc9,0x9a3d55b0b5b6d2219356b9d298894d38,0xd555d9a0da4d53b96da0d562d5502d51,0xd72da0d5a0d544d7bd936dd95a0d58b4,0x1d34e28b22a0da0d8892d584d5b395a0,0x92d594d38b2082d98d98d50598d303c,0x4d0a9b0d9b02923f8d56ad698d98de8d,0xb000d6d009d0fb05bc8d041dfb1e03b2,0xbd8dbb39000efb08b31d7aa9b3deb7af,0x617959098b233b13639667a7ae8d03b0,0x9795903b12929629f6d6268b1e6d0909,0x5d9709097760b29819d2929f6d45b292,0xe6d3332f3f8c2df95b3919d119d989d9,0x14949db4cb4904f0bc2d333907d03e93,0x794b7593396498c4d4b4939a9494b05b,0x19197817d25000a7f3d494937782b503,0x964300a27d3771929d50380a0a7704d3,0xa4481f4d79595944e4d0a42343092473,0xb447d0a53431747571934319e3d31980,0x977d9d219090a0a67d405d3d2d757d0,0x14d0d0d877d25092b4e1d8b12776b12,0x23bad000803d0f2dbad0092e2d15bad0,0xd40d5b2914f215535d2122e2d11e587d,0xf2d077d55d81e4d417d498897d594bd1,0x9692b19190bf4d1e196398888823d17b,0x4970972739624f95d3191924b1b03d31,0xd3719233d525d3756d31979595b77e9d,0x51a8977d2d17702d5191977272734fe7,0x93305d02e30920922244ff7d5719265d,0xa44924d83d3749754fa5d533275d0e9e,0xd498b31de0d99a9cad10859d8485d106,0x2d9d22e639666cad880b95d281b96aca,0xf2918d122c5d0966108d291e22b294b5,0x95922209097396274f155553d1435564,0x5d4115911816908d12b05b112169d117,0x5b29c9853d319639dad39dad179d181d,0xc5d09d950e0970984f89dc9c948d2d5d,0x1118d1a9811418b14b548d210987b109,0x4440084b577190975594f18189d214b8,0xd1158d4111795914922d5b298448173d,0x19197873d1953d2b19c9191963914968,0x1571971175579590972377396a4f878d,0xe953a35325b4f157197117575193e75b,0x4942d15b11b47b1c4f99d5578d768d05,0x47e2d554529f9d0b4999d1188d7115b1,0x9252d333965ed445580ad5ed440a4443,0x294f6d0d4f033ead3043796b0a432090,0x37d076d50d18a446ed81fad40404105b,0x1bd10bd39d40037d137d11b77d4f9d0b,0x5d2b46b0446b02b2b08ed47ed37d2bd0,0x15d595982b034d292b29092b40099ede,0xced0bed09aed298790e594059597b109,0xedfadbb36b73d1903d639eed5959ded4,0x90970909fed8883bd0969aed293b0bdf,0xbd0909bed8091bd8b109ead509d962d0,0xced7bd02bd7bd0053a33250087b12b3,0x4ded844004a9044745477bd001b4bd6b,0x7979095b70920e09396e4f4815bd1b,0x925231339602b40090fd098ed2b4446b,0x294924818bd24588b16b0091fd179590,0x1fd19363904b0089bd4007959814b05b,0x9d9709097709f4fcbd33bbd288bd3693,0x30973962fd880bbbd2abd15892fd44d1,0x30333424224b033fd3200337959234,0x1bcbd205b14b004b0242005f03dbd32,0x6644fd291e212945287d22e6396664b0,0x72796b0a47722239615f296fd4225fd5,0x81fbd404141694fd8294025f12776b14,0x1e259590ad45225959829222129447fd,0xcd390cd5959afd4229fd58fd2987959,0x1cd2698fd29c99b8bd3c9191ad35d639,0xdbfd5115195fd5d9574b5535fc92cdc9,0xfd8441146fd4a902e41bfd5151cd259f,0xfd11595955d5b2954d2945f4812cd24a,0x5f02964d03b1159efd1dfde5d147918c,0xb005908ffd47905959175f0cfd13d696,0xb58ddfd29d5d23d295b295b292b5b299,0x298810f298883cd79698b9bdffd290b7,0xd1e161d165d96d19a420f1185f59815b,0x72d60d150f195f140f1b7d1187b3cd1b,0x8bb4cdfb7911abd00f61d119d861db7d,0x2d010d40a5f59102b9b029ccd160f61d,0x90f080fc7d003bab5cd00051d0075d08,0xbd068defd51d007d4b51dc7daa00b5f0,0x29795e59dcd0a0f51d4b4b6cdc7d7902,0xfd492b6ed49dbd7d49d2949db8d2949d,0x79404144b4b9492b1b4b4b10f2979597,0x79b94b04b0f14844b817cd404144b079,0xdaad79405b15b185daad4b041d70d1ea,0xe195b2919c0f193639b949dcd0ccd18c,0xd0f191901d8ecd73cd01d193bd1948d1,0xdbbbbd7b197b19f97b191901d19e0f19,0x3901d01d8880dd7b19bb1901d4cd0e01,0x25cdbb3bb3bb3371d335b293bb319663,0xd33a33a33a3bb3bb3c994d3363d2b0dd,0x63d82b3becd235b363d6cd0e63d4bd78,0xb5bd88d0e869692a29bb3f0f1963963d,0x2a88801f99992a1b2dd42a8cd2acbbb6,0xa0b84bfcdb9996b991e2adb95d4e990e,0x68b130932109097379594092093962a2,0x920f8b1509709b6d7959221e0939ab09,0x71979595b74232e739658b141f09c0f0,0xd56bd543d5551d541f3a355532eb745,0x7da4d1fa6a181bb2e1420dfbecd79cd2,0x67b1d919719819819094aebfcd714a1f,0xb15d0f097b1555754b5819098b151f19,0x240f761d7d5f57c5f719b4d51961f578,0x61f809f5f509097b190909e5f71f7519,0x73b51758b181fe0f090950f8b15c6d17,0xb5157b3b55709eb715197706f61d7175,0x520d8dd0dd2acd520d5dbd592d5ca555,0xdc2d520d581f551f20d5a1f591f43d55,0xd89dd1dd43d25cb520dbcd9b43d9b43,0xa11ebd1aba2d111a8b11516b170920d2,0x8d14a4a1b1f128d1114a9dd2dd41ccd4,0xdd28db91fb11e4a28db2d21d4a171f12,0x93179594b52090920923964a4a2b8dd3,0x37959594442240916f47339688b12090,0xa5d0e8d080d6a81099ab3e04c1f4421,0xd2ad505371d371d353e25a8dd4dd205a,0x332222ad2add1f091f571d38b2080f2a,0xd30336f35331e226fe1f353290f35350,0xe9e900f1f53a332c1f30a1f32346f51,0x38d0005a9dd5dd40dcd5a0099d0d4d00,0xe5a38d00d5a0e1f0d1f38d05a5a002f0,0xb759097273965a5abb5b6dd38db90201,0xf31e09f8d3960967ad45719747775794,0x3968b1f1f0909bbb0f8b11795b709256,0x4149ad431324443379794592466f1b47,0x96a44045b476f8199648145b4b96a440,0xd6d186f1a9115b147ad8101f7400414b,0x4b6f1445b44902f1111f7b15b1896f11,0xc6f0a90004499ad8121f4410404b96a4,0x4b00eb31f205b1e6f0d6f0]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 146 = s27_d_7.length := by decide +kernel
def s27_d_8 : List (List Nat) := decSt W_tab 289 [0x7572d14ca5e,0x7572d14ca37,0x680995152,0x7572d14ca4c,0x7572d14d0fa,0x75759ad1e70,0x7572d14f3f9,0x771283cfa60,0x7572d4162d5,0x772c80696e1,0x1b560d31a,0x680995158,0x7572d14ca35,0x680995392,0x7572d14ca38,0x6809a99d6,0x7572d14ca39,0x6820ae938]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelNA s27_T 8 s27_d_8 := levelStepA_fast (nl := 146) (nx := s27_x_7) (decHints s27_P 774 [0x36978a7573e3961e3979666da6662666,0x666f6f6988ea3aa7393966699a296935,0x3393960e3963e3963979666c0d66630d,0x50d39396669e0d2923235b298d0d211d,0xa1d2881db0d680d621d6b0d698810d28,0xd288a3d6b0d93db0d2b0d206db0db0d8,0x3960e3979666266626d666b0db0d88b3,0x9666931d29693d1d35b29e3d4936d33e,0xd3197bb196707f6914d49e1d38f3d393,0x97983d83d5b78888f1d7193193289b11,0x983d42d83d2332d2383d7866d7212d27,0x261e24b583d83d8886d234d776d752d1,0x2e24b50964d5212d889bdd136d8b254d,0x1e282d0972ddad196dbdd7925922274d,0x784984919abd0d197bb1967bdd89b8d1,0xd2b52b55b17841d164d577915b725f1d,0x93b17f49a4d1b6d5d8d7c8d794d6b184,0xd109866d89e5dab096b4d4e3d0ab40d0,0x5da2de5d89e5d20992d0c6d400989841,0xd009d09f8deed79096ad59e8d2b4b2de,0x3a3206d35b3633a3e5d89f6d09e6d4d6,0x307d227905936a4b0492319d0f1d33a3,0x1527f4927d029d2c9d388c4d30c2d492,0xc6d45232d2a9da9d8b2e4d2624d1d222,0x79257d5922447da9d2207d221522f4d2,0xe0df0d2ba9da9d2267d42205d5d2d0cd,0x87b84dd9d598b42df0d31df0d59f0dbb,0xd6e398887d59888815df0d7bc2d77d59,0xb6915d3ad693ad8bc4d693adab4b8b52,0xd092765d093976093ad6988888a7d797,0x19f3d19cb50d6b09aa74b75909d7d775,0xd4d1a091a709d09d8d782d0934d7191a,0xf9e9d1a8995d185d5a7d6b1e2d1a51a5,0xa7b17df91af904df9cb60d1a1a888e7d,0x8b22621a1a888db45df9791a1af2d0e1,0x22b3d210d23a37922269d22253d22239,0x3de922e922229d2e95052286d23a33a3,0x9d248d279d71d2e9e9d5d0b5d555d300,0x925d0ee99bb6de9e971de1d71deae928,0x168d4cb4964e9e987b6b4b13d71d792e,0xd4b0cb70d1fa7979b9495942088d478d,0x67d427d8149e6d4a4d1162d6a495b414,0x94973d0c5d123d99b9497db935d4b049,0xdb9b999cbca9900d0eb9888f9d9999db,0xb9b93b1b7b3b33d99792eb95b44]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_x_8 := toC16 s27_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_8 : 18 = s27_d_8.length := by decide +kernel
def s27_d_9 : List (List Nat) := decSt W_tab 289 [0x68099514f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9 : LevelNA s27_T 9 s27_d_9 := levelStepA_fast (nl := 18) (nx := s27_x_8) (decHints s27_P 31 [0x798c0d7979888ea797939aa3988a39da,0x797988888840d3979d0d0e]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowNA s27_R s27_T 10 := lowSearchA s27_B s27_l_9 (by decide +kernel)

def s28_T : Nat := 182961526633267850
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOKA s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SlicePropA s28_R s28_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s28_B s17_B s17_L (by decide +kernel)
def s28_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SlicePropA s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : TabsA := (s28_C.map (mkCutA s28_Z),[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsPA s28_R s28_T s28_t := mkTabsPA (cutsGoodA s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,128,512]
def s28_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfgA s28_R s28_T s28_E s28_t 1 4095 4 12 4096 68736258049 281474976710655 s28_PM s28_QM s28_C16 := mkDagCfgA s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelNA s28_T 5 s28_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x6e0]) s28_cfg (LevelNA_nil s28_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowNA s28_R s28_T 6 := lowSearchA s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 12465028069888666876
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOKA s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceDA := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SlicePropA s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : TabsA := (s29_C.map (mkCutA s29_Z),[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsPA s29_R s29_T s29_t := mkTabsPA (cutsGoodA s29_Z_ok (by decide)) (by decide +kernel)
def s29_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s29_QM : List Nat := [1,2,256,512,4096,16384]
def s29_C16 := toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfgA s29_R s29_T s29_E s29_t 0 63 10 6 64 18300341342965825 1152921504606846975 s29_PM s29_QM s29_C16 := mkDagCfgA s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelNA s29_T 4 s29_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelNA_nil s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowNA s29_R s29_T 5 := lowSearchA s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 12460524401540771052
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOKA s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceDA := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SlicePropA s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : TabsA := (s30_C.map (mkCutA s30_Z),[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsPA s30_R s30_T s30_t := mkTabsPA (cutsGoodA s30_Z_ok (by decide)) (by decide +kernel)
def s30_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s30_QM : List Nat := [1,2,16,256,512,4096,16384]
def s30_C16 := toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfgA s30_R s30_T s30_E s30_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s30_PM s30_QM s30_C16 := mkDagCfgA s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelNA s30_T 4 s30_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelNA_nil s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowNA s30_R s30_T 5 := lowSearchA s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 9996514462254416112
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOKA s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SlicePropA s31_R s31_T (5787213827046133840,5,[1,3,4]) := mkSliceA (w := 4) s31_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SlicePropA s31_R s31_T (6148914691236517205,6,[2,1,3,4]) := mkSliceA (w := 0) s31_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SlicePropA s31_R s31_T (2459565876494606882,4,[4,2,3]) := mkSliceA (w := 1) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SlicePropA s31_R s31_T (57421771435671756,4,[0,2,4]) := mkSliceA (w := 2) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SlicePropA s31_R s31_T (12297829382473034410,5,[1,4,2,3]) := mkSliceA (w := 1) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SlicePropA s31_R s31_T (12249977906276641280,4,[1,4,2]) := mkSliceA (w := 9) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SlicePropA s31_R s31_T (18446462603027742720,6,[0,1,2,3]) := mkSliceA (w := 16) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SlicePropA s31_R s31_T (18374966859414961920,7,[0,1,2,4]) := mkSliceA (w := 8) s31_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SlicePropA s31_R s31_T (3689292520605548544,4,[0,2,3]) := mkSliceA (w := 16) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SlicePropA s31_R s31_T (3689348814741910323,5,[0,4,2,3]) := mkSliceA (w := 0) s31_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SlicePropA s31_R s31_T (17361641481138401520,6,[1,0,4,3]) := mkSliceA (w := 4) s31_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SlicePropA s31_R s31_T (17361376567555522560,4,[0,1,3]) := mkSliceA (w := 20) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SlicePropA s31_R s31_T (71777214294589695,5,[0,2,4,1]) := mkSliceA (w := 0) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SlicePropA s31_R s31_T (14699973487531969536,4,[0,2,4]) := mkSliceA (w := 10) s31_B s2_B s2_L (by decide +kernel)
def s31_Z : List SliceDA := [(5787213827046133840,5,[1,3,4]),(6148914691236517205,6,[2,1,3,4]),(2459565876494606882,4,[4,2,3]),(57421771435671756,4,[0,2,4]),(12297829382473034410,5,[1,4,2,3]),(12249977906276641280,4,[1,4,2]),(18446462603027742720,6,[0,1,2,3]),(18374966859414961920,7,[0,1,2,4]),(3689292520605548544,4,[0,2,3]),(3689348814741910323,5,[0,4,2,3]),(17361641481138401520,6,[1,0,4,3]),(17361376567555522560,4,[0,1,3]),(71777214294589695,5,[0,2,4,1]),(14699973487531969536,4,[0,2,4])]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SlicePropA s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(1,[(0,1,3)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(0,0,3),(0,1,3)]),(0,[(2,0,0)]),(8,[]),(1,[(2,1,0)]),(7,[(0,0,3),(2,1,0)]),(9,[]),(10,[(2,0,0)]),(10,[]),(7,[(0,1,2),(2,4,0)]),(11,[]),(0,[(2,2,0)]),(7,[(0,1,2),(2,3,0)]),(7,[(2,2,0)]),(0,[(1,0,1)]),(7,[]),(12,[]),(0,[(2,1,0)]),(0,[]),(6,[(2,0,0)]),(7,[(2,0,0),(2,1,0)]),(7,[(2,0,0),(2,3,0)]),(7,[(2,1,0),(2,2,0)]),(7,[(2,1,0),(2,3,0)]),(7,[(2,2,0),(2,3,0)]),(7,[(0,0,3)]),(7,[(0,1,2)]),(7,[(0,1,3)]),(7,[(0,2,3)]),(7,[(2,0,0)]),(7,[(2,1,0)]),(13,[]),(1,[(2,3,0)]),(7,[(2,3,0)])]
def s31_t : TabsA := (s31_C.map (mkCutA s31_Z),[[]],[5,6,14,15,17,20,21,23,25,27,31],[1,2,9,11,12,13,16,22,24,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsPA s31_R s31_T s31_t := mkTabsPA (cutsGoodA s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [32,64,16384,32768,131072,1048576,2097152,8388608,33554432,134217728,2147483648]
def s31_QM : List Nat := [2,4,512,2048,4096,8192,65536,4194304,16777216,67108864,268435456,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfgA s31_R s31_T s31_E s31_t 41 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s31_PM s31_QM s31_C16 := mkDagCfgA s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[25,15,13,3,7,4,1,10,22,17,9,23,20,33,14,0],[6,18,45,47,51,40,2,5,44,48,49,43,21,46,26,50],[32,41,11,42,24,36,39,28,29,31,52,53,35,54,56,57],[37,59,38,62,63,64,8,12,16,19,27,30,34,55,58,60],[61]]
def s31_d_5 : List (List Nat) := decSt W_tab 289 [0x1a2ae14a5,0x7e846d609,0x681d7ecc9,0xe02592d4c1,0x376456780,0x343eae42a,0x1a2bc19a4,0x6837df000,0x1a2b0bc73,0x6865fd503,0x1a702d922]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelNA s31_T 5 s31_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s31_P 1 [0x79]) s31_cfg (LevelNA_nil s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 11 = s31_d_5.length := by decide +kernel
def s31_d_6 : List (List Nat) := decSt W_tab 289 [0x7572e008ceb,0x1a399d667,0x1d9646a9b3f,0x1a2aeab07,0x6809966c3,0x6809953a4,0x1a2b845c0,0x75900aa279f,0x7572f326c21,0x745b3cc38,0x682378417,0x6820ae981,0x37642d9dd,0x7572e01d56f,0x680995247,0x680995dbb,0x1a2ae1de1,0x6820ae959,0x7572e87a73c,0x6809953aa,0x6820d76fc,0x6809d2779,0x1a2b0a15b,0x1a420f41f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelNA s31_T 6 s31_d_6 := levelStepA_fast (nl := 11) (nx := s31_x_5) (decHints s31_P 181 [0x9380b793e8e9e984b799a388338e9886,0x770b9b382b725271b298b6294b3886b7,0x5fb54a84a849793a1ba790b5b71b15b7,0xeb50b09ca0b093939a98b529bb3b550a,0x296a89034003029198a9993b190a195a,0x9398b99b946998b996ab921d29264b33,0xa53b291753b55500d1a71a237b227380,0x2a7c900d2912297a692b77a325755252,0x10dc99b41cb0e1931d2bb942a97]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 24 = s31_d_6.length := by decide +kernel
def s31_d_7 : List (List Nat) := decSt W_tab 289 [0x7572dbd0176,0x680995160,0x7572d14d0fa,0x680995a57,0x7572d15617a,0x6823781d4,0x7572e01d32c,0x680995158,0x7572d14ca35,0x680995392,0x6809a99d6,0x1a2ae13b8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelNA s31_T 7 s31_d_7 := levelStepA_fast (nl := 24) (nx := s31_x_6) (decHints s31_P 306 [0x3e63a8900b360489af9096b10330666,0x448a5b00a97664440400040a48a8a700,0x75912201725959221142097b221e06,0xb975959115a2007592e172595922e011,0x1d2a22341a44222097b2211220a432b6,0xc950011193951a1117a539000111e044,0xd0111093940d1520400630d0b1120d39,0x9b2e06a3da1b3000651d4e6440d11950,0x961d8b2152b670d6ada890060d309689,0xd5271d5237590d355280d52252732450,0x37b2a0d57eba0dc983a96b383aa25281,0x1b192a0e494e07e1c0d780d5b0d6960d,0xa19ea3a76e4d0d1949491b90d005b119,0xd19c0d770dfbdb419bb0ed9719b978e,0xd9d9d]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_7 : 12 = s31_d_7.length := by decide +kernel
def s31_d_8 : List (List Nat) := decSt W_tab 289 [0x68099514f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelNA s31_T 8 s31_d_8 := levelStepA_fast (nl := 12) (nx := s31_x_7) (decHints s31_P 33 [0xb9095adb4a90e5b183a4ba6095b169a6,0x20d40909c91881a6095b1]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowNA s31_R s31_T 9 := lowSearchA s31_B s31_l_8 (by decide +kernel)

def s32_T : Nat := 53762540903006399
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOKA s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SlicePropA s32_R s32_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s32_B s0_B s0_L (by decide +kernel)
def s32_Z : List SliceDA := [(14757395258967641292,4,[0,2,3])]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SlicePropA s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : TabsA := (s32_C.map (mkCutA s32_Z),[],[0,1,2,3,4,5,7],[6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsPA s32_R s32_T s32_t := mkTabsPA (cutsGoodA s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [1,2,4,8,16,32,128]
def s32_QM : List Nat := [64,256,512,1024,2048,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfgA s32_R s32_T s32_E s32_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 := mkDagCfgA s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelNA s32_T 4 s32_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelNA_nil s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowNA s32_R s32_T 5 := lowSearchA s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 211109453807616750
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOKA s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceDA := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SlicePropA s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : TabsA := (s33_C.map (mkCutA s33_Z),[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsPA s33_R s33_T s33_t := mkTabsPA (cutsGoodA s33_Z_ok (by decide)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32,64,128,512]
def s33_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfgA s33_R s33_T s33_E s33_t 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 := mkDagCfgA s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := []
def s33_d_4 : List (List Nat) := decSt W_tab 289 [0x172df4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelNA s33_T 4 s33_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelNA_nil s33_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowNA s33_R s33_T 5 := lowSearchA s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 801518207031546
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOKA s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SlicePropA s34_R s34_T (14355442858917939,4,[0,2,4]) := mkSliceA (w := 0) s34_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SlicePropA s34_R s34_T (18374966859414961920,6,[1,2,0,4]) := mkSliceA (w := 8) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SlicePropA s34_R s34_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s34_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SlicePropA s34_R s34_T (723401728380766730,5,[1,3,4]) := mkSliceA (w := 1) s34_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SlicePropA s34_R s34_T (56294136361779,4,[2,0,3]) := mkSliceA (w := 0) s34_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SlicePropA s34_R s34_T (17294086455919964160,4,[1,0,4]) := mkSliceA (w := 12) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SlicePropA s34_R s34_T (17361641481138401520,5,[1,0,3,4]) := mkSliceA (w := 4) s34_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SlicePropA s34_R s34_T (71777214294589695,5,[0,2,1,4]) := mkSliceA (w := 0) s34_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SlicePropA s34_R s34_T (3689348814741910323,6,[0,2,3,4]) := mkSliceA (w := 0) s34_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SlicePropA s34_R s34_T (11574427654092267680,4,[1,3,4]) := mkSliceA (w := 5) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SlicePropA s34_R s34_T (1085102592571150095,6,[0,1,3,4]) := mkSliceA (w := 0) s34_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SlicePropA s34_R s34_T (281470681808895,5,[1,2,0,3]) := mkSliceA (w := 0) s34_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SlicePropA s34_R s34_T (280375465148160,4,[1,2,0]) := mkSliceA (w := 8) s34_B s2_B s2_L (by decide +kernel)
def s34_Z : List SliceDA := [(14355442858917939,4,[0,2,4]),(18374966859414961920,6,[1,2,0,4]),(12297829382473034410,6,[1,2,3,4]),(723401728380766730,5,[1,3,4]),(56294136361779,4,[2,0,3]),(17294086455919964160,4,[1,0,4]),(17361641481138401520,5,[1,0,3,4]),(71777214294589695,5,[0,2,1,4]),(3689348814741910323,6,[0,2,3,4]),(11574427654092267680,4,[1,3,4]),(1085102592571150095,6,[0,1,3,4]),(281470681808895,5,[1,2,0,3]),(280375465148160,4,[1,2,0])]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SlicePropA s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,2,0)]),(2,[]),(2,[(2,2,0)]),(3,[(2,1,0)]),(4,[]),(2,[(2,3,0)]),(3,[(2,2,0)]),(3,[]),(5,[]),(6,[]),(7,[]),(8,[]),(1,[]),(2,[(1,0,2)]),(3,[(1,1,0)]),(9,[]),(2,[(2,0,0)]),(3,[(2,0,0)]),(10,[]),(11,[]),(12,[]),(8,[(2,0,0)]),(1,[(2,2,0)]),(8,[(2,1,0)]),(1,[(2,0,0)]),(10,[(1,1,2)]),(10,[(2,1,0)]),(10,[(2,2,0)]),(10,[(2,3,0)])]
def s34_t : TabsA := (s34_C.map (mkCutA s34_Z),[[]],[1,3,4,5,6,11,12,14,15,17],[2,8,9,10,13,16,19,21,22,25,28,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsPA s34_R s34_T s34_t := mkTabsPA (cutsGoodA s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,16,32,64,2048,4096,16384,32768,131072]
def s34_QM : List Nat := [4,256,512,1024,8192,65536,524288,2097152,4194304,33554432,268435456,2147483648]
def s34_C16 := toC16 s34_t.cuts
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfgA s34_R s34_T s34_E s34_t 30 4095 10 12 4096 (ofL [281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975]) s34_PM s34_QM s34_C16 := mkDagCfgA s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[2,12,8,0,13,5,11,19,20,9,10,21,17,6,3,14],[16,30,7,18,41,42,22,43,24,4,31,15,34,37,40,44],[48,49,51,55,59,32,33,35,36,38,39,23,45,50,53,54],[56,57,58,61,29,46,47,52,25,60,62,1,63,27,65,66],[67,68,69,70,72,26,64,71,28,73,74]]
def s34_d_5 : List (List Nat) := decSt W_tab 289 [0x34700b72d,0x22ccbd818,0x8054fba418,0x3f4de2335,0xb10f15c8bb,0x9f2f855794,0x343eb5cf5,0x346e9c217,0x1a2ae14a9,0x8054fb1be5,0x343eaff42,0x80550e35f4,0x80550e3952,0x1b9f47e5f1,0x1ba0babc2f,0x6e82e5d3e,0x6e82e609c,0x7ee06cc29,0x68218ef24,0x1a2bc19a4,0x68224640e,0x343f60a0a,0x6820df09c,0x6820defa6,0x1a2b11a26,0x6865faea2,0x1a702d922,0x346cc76c4,0x6a0416c2c,0x4e699e608,0x6820ae9ab,0x360ae332e,0x3118d2557]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelNA s34_T 5 s34_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelNA_nil s34_T 4) rfl rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_n_5 : 33 = s34_d_5.length := by decide +kernel
def s34_d_6 : List (List Nat) := decSt W_tab 289 [0x6820da524,0x1a2b0cfa4,0x68113a9af,0xc7e17c083edc,0x1d8a68454d5,0x682a7a82c,0x70c28adab,0xc7e17d79d6d8,0x90dfef777dfa,0x6820ae9ec,0x6820d90ce,0x758ce515db8,0x343eaa734,0x90dfee2d66bc,0x312fc2c2d,0x20afe7b5179,0x6820ae999,0x80550e35eb,0x6979e4768,0x6979f8fe6,0x1b9f47dbc8,0x90dfee05e607,0x90dfee072e85,0x90dfef777de7,0x7734899e6973,0x772fabb32999,0x6e82e5d35,0x6edef9bda,0x7573fc789a7,0x7573fc8d225,0x680995dbb,0x6820af361,0x7572d14d465,0x1a2ae1de1,0x6809953fd,0x6809d2779,0x6820d76db,0x1a2b0a15b,0x6837dc99f,0x7572e87aaa3,0x1a420f41f,0x682246405,0x343ea91c1,0x7572d14caaa,0x1d8a6844333]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelNA s34_T 6 s34_d_6 := levelStepA_fast (nl := 33) (nx := s34_x_5) (decHints s34_P 254 [0x12a88b32823229988508559981b30383,0xa34afaeb326224a3eadb3379da8432a0,0xbea5a8fb30fb3fb300d2b3801b36646d,0x8b3b552b898b29897a95a5900d059590,0x520d6adb3cb320d7b2e310d198b3b589,0xb1d93a0af96b3a8b1c9797b55398c933,0x6840d093368c9397a5f916a557a197b1,0xe9d0d278940de0d8b296389093689093,0xf95959aa1a8a406950d6988a4b1049e9,0xb971b94bb9860d8db00e498aaa99a090,0x85b9a6b15a570d0b5b8a8160d01d38ba,0xd31b80da9877aa9a92bba1a471aa0d19,0x90b4baa5b499b0d391ba0d1350d31911,0x21d2]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_n_6 : 45 = s34_d_6.length := by decide +kernel
def s34_d_7 : List (List Nat) := decSt W_tab 289 [0x6809953bb,0x7572d14ca4c,0x6820ae94b,0x7572d14ca45,0x75759ad1e70,0x6979e475f,0x90dfee05e5fe,0x7734899e6730,0x7573fc7899e,0x680995158,0x680995392,0x6809a99d6,0x6820ae938,0x7572d14ca3c,0x1a2ae13b8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelNA s34_T 7 s34_d_7 := levelStepA_fast (nl := 45) (nx := s34_x_6) (decHints s34_P 350 [0xa6da267312a5993220011831e24e05e1,0x5e05a600d22fa364a423064642461e0e,0x51e04627518c9226a30020d62210d322,0x297a8b294829f91e12022109bb250ab2,0x4e0d1e17b54d0d419cb11140d1929712,0x7b1f90510d150d5449a19118a8442b54,0x9291196b02272558f0d1aa4829711e0d,0x297480d63860606329ba19770d246772,0xe2aae98a8cb227e05b46ca3a0d4490d8,0xdb5e1e1d188b0ddb2211de90030da0d1,0x51d11ddb0101d370d501d3ab5496a349,0x195bf0d0a9a19eb5e25e781d571d361d,0x2d699931e4f1d2e48891d1961deb2207,0x1d1971d3b0d804193960d37b369ab190,0x9badb5db55909c95482976b108c1d399,0xd592a5098097bdb50922d39a1d521d80,0x1d2b00939c0d50deb540d5396b4a59c0,0xc1d39b1dc0d81d54]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_n_7 : 15 = s34_d_7.length := by decide +kernel
def s34_d_8 : List (List Nat) := decSt W_tab 289 [0x68099514f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelNA s34_T 8 s34_d_8 := levelStepA_fast (nl := 15) (nx := s34_x_7) (decHints s34_P 33 [0x485a74700d1fa814a10ea082a070991,0x88d94c976a120d]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowNA s34_R s34_T 9 := lowSearchA s34_B s34_l_8 (by decide +kernel)

def s35_T : Nat := 16932690160745512956
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOKA s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SlicePropA s35_R s35_T (6148914691236517205,7,[1,2,3,4]) := mkSliceA (w := 0) s35_B s23_B s23_L (by decide +kernel)
def s35_Z : List SliceDA := [(6148914691236517205,7,[1,2,3,4])]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SlicePropA s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : TabsA := (s35_C.map (mkCutA s35_Z),[],[2,4,8,10,12,18,19,20,21,25,27,29,30],[0,17,24,26,28])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsPA s35_R s35_T s35_t := mkTabsPA (cutsGoodA s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,16,256,1024,4096,262144,524288,1048576,2097152,33554432,134217728,536870912,1073741824]
def s35_QM : List Nat := [1,131072,16777216,67108864,268435456]
def s35_C16 := toC16 s35_t.cuts
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfgA s35_R s35_T s35_E s35_t 1 31 13 5 32 (ofL [37191016277640225,1]) (ofL [1152921504606846975,31]) s35_PM s35_QM s35_C16 := mkDagCfgA s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_7 : List (List Nat) := decSt W_tab 289 [0x68099514f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelNA s35_T 7 s35_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x10fe0]) s35_cfg (LevelNA_nil s35_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowNA s35_R s35_T 8 := lowSearchA s35_B s35_l_7 (by decide +kernel)

def s36_T : Nat := 12299045794520956156
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,18,26),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOKA s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SlicePropA s36_R s36_T (71777214294589695,6,[0,1,2,4]) := mkSliceA (w := 0) s36_B s26_B s26_L (by decide +kernel)
def s36_Z : List SliceDA := [(71777214294589695,6,[0,1,2,4])]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SlicePropA s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : TabsA := (s36_C.map (mkCutA s36_Z),[],[2,4,10,11,13,18,21,25,27],[0,9,16,20,22,26])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsPA s36_R s36_T s36_t := mkTabsPA (cutsGoodA s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,16,1024,2048,8192,262144,2097152,33554432,134217728]
def s36_QM : List Nat := [1,512,65536,1048576,4194304,67108864]
def s36_C16 := toC16 s36_t.cuts
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfgA s36_R s36_T s36_E s36_t 1 63 9 6 64 285942833483841 18014398509481983 s36_PM s36_QM s36_C16 := mkDagCfgA s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_6 : List (List Nat) := decSt W_tab 289 [0x68099514f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelNA s36_T 6 s36_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x8e0]) s36_cfg (LevelNA_nil s36_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowNA s36_R s36_T 7 := lowSearchA s36_B s36_l_6 (by decide +kernel)

def s37_T : Nat := 18445863760891482960
def s37_R : List Nat := [0,1,2,3,4,5]
def s37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8),(4,5,21),(5,2,34)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOKA s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SlicePropA s37_R s37_T (18374966859414961920,7,[5,4,0,2,1]) := mkSliceA (w := 8) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SlicePropA s37_R s37_T (12297829382473034410,10,[5,4,3,2,1]) := mkSliceA (w := 1) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SlicePropA s37_R s37_T (14757395258967641292,7,[5,3,4,2,0]) := mkSliceA (w := 2) s37_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SlicePropA s37_R s37_T (17361641481138401520,8,[5,4,3,0,1]) := mkSliceA (w := 4) s37_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SlicePropA s37_R s37_T (15728880,5,[4,0,1]) := mkSliceA (w := 4) s37_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SlicePropA s37_R s37_T (281470681808895,10,[5,3,1,2,0]) := mkSliceA (w := 0) s37_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SlicePropA s37_R s37_T (71777214294589695,9,[5,4,2,0,1]) := mkSliceA (w := 0) s37_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SlicePropA s37_R s37_T (4294967295,9,[2,4,3,0,1]) := mkSliceA (w := 0) s37_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SlicePropA s37_R s37_T (12297829379609722880,7,[4,1,3,2]) := mkSliceA (w := 33) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SlicePropA s37_R s37_T (187647121162240,5,[1,3,2]) := mkSliceA (w := 33) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SlicePropA s37_R s37_T (18446744069414584320,8,[4,1,3,2,0]) := mkSliceA (w := 32) s37_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_11 : SlicePropA s37_R s37_T (187647121205930,8,[5,3,1,2]) := mkSliceA (w := 1) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_12 : SlicePropA s37_R s37_T (6148914691236517205,7,[5,2,3,4,1]) := mkSliceA (w := 0) s37_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_13 : SlicePropA s37_R s37_T (47851476196393130,7,[4,5,1,2]) := mkSliceA (w := 1) s37_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_14 : SlicePropA s37_R s37_T (281470681743360,7,[1,3,2,0]) := mkSliceA (w := 32) s37_B s23_B s23_L (by decide +kernel)
def s37_Z : List SliceDA := [(18374966859414961920,7,[5,4,0,2,1]),(12297829382473034410,10,[5,4,3,2,1]),(14757395258967641292,7,[5,3,4,2,0]),(17361641481138401520,8,[5,4,3,0,1]),(15728880,5,[4,0,1]),(281470681808895,10,[5,3,1,2,0]),(71777214294589695,9,[5,4,2,0,1]),(4294967295,9,[2,4,3,0,1]),(12297829379609722880,7,[4,1,3,2]),(187647121162240,5,[1,3,2]),(18446744069414584320,8,[4,1,3,2,0]),(187647121205930,8,[5,3,1,2]),(6148914691236517205,7,[5,2,3,4,1]),(47851476196393130,7,[4,5,1,2]),(281470681743360,7,[1,3,2,0])]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SlicePropA s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_14
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,3,0),(1,5,1)]),(1,[(2,4,0),(0,5,3),(1,6,2),(2,3,0),(1,8,1)]),(2,[(2,3,0),(1,5,2)]),(3,[(2,4,0),(1,5,2)]),(4,[]),(5,[(2,2,0),(0,5,3),(1,6,1)]),(4,[(2,2,0)]),(3,[(1,2,1),(0,4,5),(2,6,0)]),(1,[(2,3,0),(1,5,4),(1,5,1),(2,2,0),(0,8,6)]),(5,[(2,2,0),(0,5,3),(1,6,1),(2,7,0)]),(3,[(2,4,0)]),(0,[(0,2,3)]),(1,[(0,4,0),(2,3,0),(1,6,4)]),(1,[(2,4,0),(2,3,0),(1,6,4)]),(1,[(2,3,0),(1,5,4),(2,2,0)]),(1,[(2,3,0),(1,5,4),(2,0,0)]),(6,[(0,3,2),(2,4,0)]),(0,[(0,2,3),(1,5,4)]),(5,[(0,4,3),(0,2,0),(1,3,1)]),(5,[(0,4,3),(0,2,0),(2,5,0)]),(5,[(0,4,3),(0,2,0),(2,3,0)]),(5,[(0,4,3),(0,2,0),(2,1,0)]),(5,[(0,4,3),(2,5,0)]),(7,[(0,3,0),(2,5,0)]),(5,[(0,4,3),(2,3,0)]),(8,[]),(9,[]),(5,[(0,4,3),(1,5,2),(0,6,0),(1,3,1)]),(5,[(0,4,3),(1,5,2),(0,6,0),(2,5,0)]),(5,[(0,4,3),(1,5,2),(0,6,0),(2,3,0)]),(5,[(0,4,3),(1,5,2),(0,6,0),(2,1,0)]),(6,[(0,3,2),(2,5,0)]),(5,[(0,4,3),(1,3,1),(2,5,0)]),(7,[(0,3,0),(1,0,2),(2,5,0)]),(5,[(0,4,3),(1,3,1),(2,2,0)]),(10,[(0,4,3),(1,3,2)]),(5,[(0,4,3),(1,3,1),(2,0,0)]),(5,[(0,4,3),(2,5,0),(2,2,0)]),(7,[(0,3,0),(2,5,0),(2,4,0)]),(10,[(0,4,3),(2,5,0)]),(5,[(0,4,3),(2,5,0),(2,1,0)]),(4,[(2,1,0)]),(5,[(0,4,3),(2,5,0),(2,0,0)]),(5,[(0,4,3),(2,2,0),(2,3,0)]),(5,[(0,4,3),(2,2,0),(2,1,0)]),(10,[(0,4,3),(2,1,0)]),(5,[(0,4,3),(2,2,0),(2,0,0)]),(2,[(0,4,3)]),(11,[]),(5,[(0,4,3),(1,5,2)]),(10,[(0,4,3),(2,3,0)]),(10,[(0,4,3),(2,2,0)]),(5,[(0,4,3),(2,3,0),(1,6,1)]),(5,[(0,4,3),(2,3,0),(2,1,0)]),(5,[(0,4,3),(2,3,0),(2,0,0)]),(5,[(0,4,3),(2,1,0),(2,0,0)]),(3,[(2,3,0)]),(1,[(2,4,0),(0,5,3)]),(1,[(2,3,0),(1,5,4)]),(6,[(0,3,2),(0,4,0),(2,5,0)]),(3,[]),(3,[(2,3,0),(2,4,0)]),(3,[(2,4,0),(1,5,0)]),(0,[(0,2,3),(2,4,0)]),(1,[(2,4,0)]),(1,[]),(12,[]),(13,[(0,2,1)]),(13,[(0,2,1),(2,3,0)]),(3,[(0,4,0),(2,3,0)]),(5,[(0,4,3),(0,2,0),(1,3,1),(2,5,0)]),(0,[(0,2,3),(0,4,0)]),(5,[(0,4,3),(0,2,0),(1,3,1),(2,2,0)]),(1,[(0,4,0),(2,4,0)]),(1,[(0,4,0),(2,2,0)]),(1,[(2,3,0),(2,4,0),(1,6,0)]),(1,[(0,4,0),(2,4,0),(2,3,0)]),(5,[(0,4,3),(0,2,0),(2,5,0),(2,2,0)]),(1,[(0,4,0),(2,3,0),(2,2,0)]),(5,[(0,4,3),(0,2,0),(2,5,0),(2,1,0)]),(5,[(0,4,3),(0,2,0),(2,2,0),(2,3,0)]),(6,[(0,3,2),(2,4,0),(1,6,0)]),(5,[(0,4,3),(0,2,0),(2,2,0),(2,1,0)]),(13,[(2,2,0)]),(13,[(2,1,0)]),(0,[(0,2,3),(2,5,0)]),(6,[(0,3,2),(2,5,0),(2,4,0)]),(13,[(2,3,0),(2,2,0)]),(5,[(0,4,3),(1,3,1),(2,5,0),(2,2,0)]),(13,[(2,3,0),(2,1,0)]),(5,[(0,4,3),(1,3,1),(2,5,0),(2,0,0)]),(5,[(0,4,3),(1,3,1),(2,2,0),(1,7,0)]),(0,[(0,2,3),(2,0,0)]),(5,[(0,4,3),(1,3,1),(2,2,0),(1,7,1)]),(5,[(0,4,3),(1,3,1),(2,2,0),(2,0,0)]),(5,[(0,4,3),(1,3,1),(2,0,0),(0,7,2)]),(1,[(2,4,0),(1,5,0)]),(1,[(2,4,0),(2,2,0)]),(1,[(2,4,0),(2,0,0)]),(1,[(2,2,0),(2,0,0)]),(5,[(0,4,3),(2,5,0),(2,2,0),(1,7,0)]),(1,[(2,4,0),(2,3,0),(2,2,0)]),(5,[(0,4,3),(2,5,0),(2,2,0),(2,1,0)]),(1,[(2,4,0),(2,3,0)]),(1,[(2,4,0),(2,3,0),(2,0,0)]),(5,[(0,4,3),(2,5,0),(2,2,0),(2,0,0)]),(7,[(0,3,0),(2,4,0)]),(1,[(2,3,0),(2,2,0),(2,0,0)]),(5,[(0,4,3),(2,5,0),(2,1,0),(2,0,0)]),(1,[(2,3,0),(2,0,0),(0,6,4)]),(5,[(0,4,3),(2,5,0),(2,0,0),(0,7,2)]),(5,[(0,4,3),(2,2,0),(0,6,3),(1,7,1)]),(13,[]),(5,[(0,4,3),(2,2,0),(1,6,0),(2,3,0)]),(5,[(0,4,3),(2,2,0),(1,6,0),(2,1,0)]),(5,[(0,4,3),(2,2,0),(2,0,0),(0,7,2)]),(5,[(0,4,3),(2,2,0),(0,6,5),(1,7,1)]),(12,[(2,4,0)]),(5,[(0,4,3),(2,2,0),(0,6,5),(1,7,0)]),(1,[(0,4,3),(2,5,0),(2,4,0)]),(5,[(0,4,3),(2,2,0),(0,6,3),(1,7,0)]),(5,[(0,4,3),(2,2,0),(2,3,0),(1,7,1)]),(1,[(2,4,0),(2,3,0),(1,6,2)]),(5,[(0,4,3),(2,2,0),(2,3,0),(2,1,0)]),(5,[(0,4,3),(2,2,0),(2,3,0),(2,0,0)]),(5,[(0,4,3),(2,2,0),(2,1,0),(2,0,0)]),(5,[(0,4,3),(2,3,0),(2,0,0),(0,7,2)]),(5,[(0,4,3),(2,1,0),(2,0,0),(0,7,2)]),(1,[(0,4,3),(1,4,3),(2,5,0),(0,7,6)]),(2,[(2,3,0)]),(5,[(0,2,3),(1,2,3),(2,5,0),(0,7,6)]),(2,[]),(12,[(0,4,0)]),(2,[(2,4,0)]),(5,[(1,2,3),(0,4,5),(0,2,0),(2,6,0)]),(5,[(1,2,3),(0,4,5),(2,6,0),(2,2,0)]),(12,[(2,2,0)]),(5,[(1,2,3),(0,4,5),(2,6,0),(2,1,0)]),(12,[(2,0,0)]),(5,[(1,2,3),(0,4,5),(2,6,0),(2,0,0)]),(2,[(2,1,0)]),(5,[(1,2,3),(0,4,5),(2,2,0),(2,1,0)]),(5,[(1,2,3),(0,4,5),(2,2,0),(2,0,0)]),(5,[(1,2,3),(0,4,5),(2,0,0),(0,7,2)]),(2,[(2,0,0)]),(10,[]),(10,[(2,1,0),(2,3,0)]),(5,[(1,1,2),(2,3,0),(0,1,3)]),(3,[(0,1,4),(1,5,2)]),(1,[(2,3,0),(1,5,1)]),(5,[(1,2,1),(0,3,5),(2,3,0)]),(10,[(2,3,0),(1,5,0)]),(1,[(1,4,2),(2,3,0),(1,6,2),(1,6,1)]),(5,[(1,2,1),(2,3,0),(1,6,1)]),(1,[(1,4,2),(2,3,0),(1,6,5),(1,6,1)]),(5,[(2,3,0)]),(5,[(1,2,1),(2,3,0),(1,6,5)]),(5,[(0,2,0),(1,3,1),(0,4,6)]),(5,[(0,2,0),(1,3,1),(0,4,6),(2,7,0)]),(5,[(0,2,0),(1,3,1),(0,4,6),(2,2,0)]),(2,[(1,3,1)]),(1,[(0,4,0),(1,3,2),(0,4,6),(2,7,0)]),(5,[(0,2,0),(1,3,1),(0,2,6),(2,7,0)]),(10,[(2,3,0),(2,2,0)]),(5,[(0,2,0),(2,2,0),(1,6,3),(0,4,7)]),(1,[(0,4,0),(2,4,0),(2,3,0),(1,7,1)]),(5,[(0,2,0),(2,2,0),(2,3,0)]),(5,[(0,2,0),(2,2,0)]),(6,[(2,4,0),(1,5,0),(2,2,0)]),(1,[(0,4,0),(2,4,0),(2,3,0),(2,2,0)]),(5,[(0,2,0),(2,2,0),(2,3,0),(2,1,0)]),(1,[(0,4,0),(2,3,0),(1,6,1)]),(5,[(0,2,3),(0,2,0),(2,3,0)]),(1,[(0,4,0),(2,3,0),(1,6,4),(1,6,1)]),(5,[(0,2,0),(2,3,0)]),(5,[(0,2,0),(2,3,0),(1,6,2)]),(5,[(1,3,1),(0,4,5),(1,6,2),(0,7,0)]),(5,[(1,3,1),(0,4,5),(2,2,0)]),(10,[(1,3,2),(0,4,5)]),(5,[(1,3,1),(0,4,5),(2,0,0)]),(5,[(1,3,1),(0,4,5),(2,6,0),(2,2,0)]),(5,[(1,3,1),(0,4,5),(2,6,0),(2,0,0)]),(5,[(1,3,1),(0,4,5),(2,2,0),(1,7,0)]),(5,[(1,3,1),(0,4,5),(2,2,0),(2,0,0)]),(5,[(1,3,1),(0,4,5),(2,0,0),(0,7,2)]),(5,[(2,2,0),(1,5,0),(2,6,0)]),(10,[(2,2,0)]),(10,[(2,1,0),(2,2,0)]),(5,[(1,3,0),(0,4,5),(2,2,0),(2,1,0)]),(8,[(2,1,0),(2,2,0)]),(6,[]),(6,[(2,4,0)]),(5,[(2,2,0),(0,5,3),(1,6,1),(2,3,0)]),(1,[(2,4,0),(0,5,3),(1,6,2),(2,3,0)]),(1,[(2,4,0),(0,5,3),(1,6,2),(2,0,0)]),(5,[(2,2,0),(0,5,3),(1,6,1),(2,0,0)]),(1,[(2,4,0),(0,5,3),(2,3,0),(1,7,1)]),(5,[(2,2,0),(0,5,3)]),(5,[(2,2,0),(1,5,3),(1,5,0),(0,4,6)]),(5,[(2,2,0),(1,5,0),(2,1,0)]),(2,[(2,1,0),(0,5,3)]),(6,[(2,4,0),(1,5,0),(2,6,0)]),(1,[(2,4,0),(1,5,0),(2,3,0),(1,7,1)]),(14,[]),(5,[(2,2,0),(1,5,0),(2,3,0)]),(8,[(2,2,0)]),(5,[(2,2,0),(1,5,0),(2,3,0),(2,1,0)]),(1,[(2,4,0),(1,5,0),(2,3,0),(2,2,0)]),(10,[(2,3,0)]),(5,[(2,2,0),(0,5,3),(2,3,0)]),(1,[(2,4,0),(2,3,0),(1,6,1)]),(5,[(0,2,3),(2,2,0),(2,3,0)]),(8,[(2,1,0)]),(5,[(2,2,0),(2,3,0),(2,0,0),(0,7,2)]),(1,[(2,4,0),(2,3,0),(1,6,4),(1,6,1)]),(5,[(2,2,0),(2,3,0)]),(5,[(2,2,0),(2,3,0),(1,6,2)]),(1,[(2,4,0),(2,3,0),(2,0,0),(0,7,4)]),(7,[(2,4,0)]),(5,[(2,2,0),(2,1,0),(2,0,0),(0,7,2)]),(1,[(2,4,0),(0,5,3),(1,6,2),(2,7,0)]),(0,[]),(1,[(2,4,0),(0,5,3),(1,6,0),(2,3,0)]),(5,[(2,2,0),(0,5,3),(1,6,0),(2,3,0)]),(5,[(2,2,0),(0,5,3),(1,6,0),(2,1,0)]),(5,[(2,2,0),(1,5,3),(0,4,6),(2,7,0)]),(5,[(2,2,0),(1,5,3),(0,4,6),(2,1,0)]),(5,[(2,2,0),(1,5,3),(0,4,6),(2,0,0)]),(1,[(2,4,0),(1,5,3),(2,2,0),(0,7,6)]),(5,[(2,2,0),(1,5,3),(2,1,0),(0,7,6)]),(5,[(2,2,0),(1,5,0)]),(1,[(2,4,0),(1,5,0),(2,2,0)]),(3,[(2,4,0),(1,2,1)]),(5,[(2,2,0),(2,3,0),(0,1,3)]),(5,[(2,2,0),(2,3,0),(0,0,3)]),(1,[(2,4,0),(2,3,0),(1,6,1),(2,2,0)]),(5,[(2,2,0),(2,3,0),(2,1,0)]),(5,[(2,2,0),(2,1,0)]),(1,[(2,4,0),(2,3,0),(1,6,1),(2,0,0)]),(5,[(2,2,0),(2,3,0),(2,0,0)]),(5,[(2,2,0),(2,0,0)]),(1,[(2,4,0),(2,3,0),(1,6,2),(1,6,1)]),(5,[(2,2,0),(2,3,0),(1,6,1)]),(1,[(2,4,0),(2,3,0),(2,2,0),(2,0,0)]),(5,[(2,2,0),(2,3,0),(2,1,0),(2,0,0)]),(1,[(2,3,0),(1,5,1),(0,4,6),(1,7,2)]),(6,[(2,2,0),(1,5,1),(0,4,6)]),(5,[(2,3,0),(0,2,5),(1,6,1)]),(5,[(2,3,0),(0,2,3),(0,5,2)]),(1,[(2,3,0),(1,5,1),(2,2,0)]),(1,[(2,3,0),(1,5,1),(2,0,0)]),(3,[(1,4,1),(1,2,1)]),(5,[(0,2,3),(2,3,0),(2,1,0)]),(5,[(0,2,3),(2,3,0),(2,0,0)]),(3,[(1,2,1),(0,4,5)]),(4,[(0,2,0)]),(1,[(2,3,0),(1,5,1),(1,2,6),(0,4,7)]),(5,[(2,3,0),(1,1,5),(0,2,6)]),(5,[(2,3,0),(1,5,1)]),(1,[(2,3,0),(1,5,1),(2,0,0),(0,7,4)]),(5,[(2,3,0),(2,0,0),(0,6,2)]),(1,[(2,3,0),(1,5,4),(1,5,1)]),(1,[(2,3,0),(1,5,4),(1,5,1),(0,4,7)]),(5,[(2,3,0),(1,5,2),(0,2,5)]),(1,[(2,3,0),(1,5,4),(1,5,1),(0,6,2)]),(5,[(2,3,0),(1,5,2),(0,6,1)]),(1,[(2,3,0),(1,5,4),(1,5,1),(0,6,0)]),(5,[(2,3,0),(1,5,2),(0,6,0)]),(1,[(2,3,0),(1,5,4),(1,5,1),(2,2,0)]),(5,[(2,3,0),(2,1,0)]),(5,[(2,3,0),(1,5,2),(2,1,0)]),(1,[(2,3,0),(1,5,4),(1,5,1),(2,0,0)]),(5,[(2,3,0),(2,0,0)]),(5,[(2,3,0),(1,5,2),(2,0,0)]),(5,[(2,3,0),(1,5,2),(2,1,0),(0,7,6)]),(1,[(2,3,0),(1,5,4),(2,2,0),(0,7,6)]),(1,[(2,3,0),(1,5,2),(1,5,1)]),(5,[(2,3,0),(1,5,2)]),(5,[(0,2,3),(2,5,0),(2,3,0)]),(5,[(2,3,0),(0,1,3),(2,6,0)]),(1,[(2,3,0),(2,2,0),(2,0,0),(0,7,4)]),(5,[(2,3,0),(2,1,0),(2,0,0),(0,7,2)]),(5,[(0,4,3),(0,5,2),(1,6,1)]),(6,[(0,3,2),(0,5,4)]),(5,[(0,4,3),(0,5,2),(1,5,2)]),(1,[(0,4,3),(1,4,3)]),(1,[(0,4,3)]),(7,[(0,3,0),(0,5,4)]),(5,[(0,4,3),(0,2,0)]),(5,[(0,4,3),(0,5,2),(0,2,0)]),(5,[(0,4,3),(1,3,1)]),(5,[(0,4,3),(0,5,2),(1,3,1)]),(12,[(1,1,2)]),(3,[(0,3,4)]),(1,[(2,4,0),(1,5,3)]),(5,[(0,4,3),(2,2,0)]),(5,[(0,4,3),(0,5,2),(2,2,0)]),(12,[(2,1,0)]),(5,[(0,4,3),(0,5,2),(2,3,0)]),(1,[(0,4,3),(2,3,0)]),(5,[(0,4,3),(2,1,0)]),(5,[(0,4,3),(0,5,2),(2,1,0)]),(5,[(0,4,3),(0,5,2),(2,0,0)]),(6,[(0,3,2),(1,5,4)]),(5,[(0,4,3),(1,5,1)]),(5,[(0,4,3),(1,5,2),(1,5,1)]),(1,[(1,4,3)]),(5,[(0,4,3),(0,2,3)]),(5,[(0,4,3),(1,5,2),(0,2,3)]),(3,[(1,3,4)]),(5,[(0,4,3),(1,5,2),(0,2,0)]),(7,[(0,3,0),(1,5,4)]),(1,[(0,4,0)]),(5,[(0,4,3),(1,5,2),(1,6,1)]),(5,[(0,4,3),(1,5,2),(0,6,0)]),(1,[(1,3,4),(0,5,0)]),(5,[(0,4,3),(1,5,2),(1,3,1)]),(1,[(2,3,0)]),(5,[(0,4,3),(1,5,2),(2,5,0)]),(1,[(1,3,4),(2,3,0)]),(5,[(0,4,3),(1,5,2),(2,2,0)]),(5,[(0,4,3),(1,5,2),(2,6,0)]),(5,[(0,4,3),(1,5,2),(2,3,0)]),(5,[(0,4,3),(1,5,2),(2,1,0)]),(5,[(0,4,3),(1,5,2),(2,0,0)]),(5,[(0,4,3),(2,0,0)]),(5,[(0,4,3),(1,5,1),(0,2,6)]),(5,[(0,4,3),(1,5,1),(0,2,0)]),(5,[(0,4,3),(1,5,1),(2,5,0)]),(1,[(1,3,2),(2,3,0)]),(5,[(0,4,3),(1,5,1),(2,2,0)]),(5,[(0,4,3),(1,5,1),(2,3,0)]),(5,[(0,4,3),(1,5,1),(2,6,0)]),(5,[(0,4,3),(1,5,1),(2,0,0)]),(5,[(0,4,3),(1,5,0),(0,2,6)]),(5,[(0,4,3),(1,5,0),(1,3,1)]),(5,[(0,4,3),(1,5,0),(2,5,0)]),(1,[(1,3,0),(2,3,0)]),(5,[(0,4,3),(1,5,0),(2,2,0)]),(5,[(0,4,3),(1,5,0),(2,3,0)]),(5,[(0,4,3),(1,5,0),(2,1,0)]),(5,[(0,4,3),(0,2,3),(1,6,1)]),(5,[(0,4,3),(0,2,3),(0,2,0)]),(5,[(0,4,3),(0,2,3),(2,5,0)]),(5,[(0,4,3),(0,2,3),(2,6,0)]),(1,[(0,4,3),(2,4,0)]),(5,[(0,4,3),(0,2,3),(2,2,0)]),(5,[(0,4,3),(0,2,3),(2,1,0)]),(5,[(0,4,3),(0,2,3),(2,0,0)]),(5,[(0,4,3),(1,2,1),(0,2,0)]),(5,[(0,4,3),(1,2,1),(0,3,6)]),(5,[(0,4,3),(1,2,1),(0,6,0)]),(1,[(1,4,2),(2,3,0)]),(5,[(0,4,3),(1,2,1),(2,5,0)]),(5,[(0,4,3),(1,2,1),(2,2,0)]),(5,[(0,4,3),(1,2,1),(2,3,0)]),(5,[(0,4,3),(1,2,1),(2,6,0)]),(5,[(0,4,3),(1,2,1),(2,0,0)]),(1,[(0,4,0),(2,3,0)]),(5,[(0,4,3),(0,2,0),(2,2,0)]),(5,[(0,4,3),(1,2,0),(1,3,1)]),(5,[(0,4,3),(1,2,0),(0,3,6)]),(1,[(1,4,0),(2,3,0)]),(5,[(0,4,3),(1,2,0),(2,5,0)]),(5,[(0,4,3),(1,2,0),(2,2,0)]),(5,[(0,4,3),(1,2,0),(2,3,0)]),(5,[(0,4,3),(1,2,0),(2,1,0)]),(13,[(2,3,0)]),(1,[(1,2,0),(2,3,0)]),(5,[(0,4,3),(1,1,0),(2,5,0)]),(5,[(0,4,3),(1,1,0),(2,2,0)]),(5,[(0,4,3),(2,5,0),(0,6,2)]),(1,[(2,3,0),(0,5,4)]),(1,[(2,3,0),(2,2,0)]),(1,[(2,3,0),(2,0,0)]),(5,[(0,4,3),(2,2,0),(1,6,5)]),(5,[(0,4,3),(2,2,0),(0,6,3)]),(5,[(0,4,3),(2,2,0),(1,6,1)]),(5,[(0,4,3),(2,2,0),(1,6,0)]),(5,[(0,4,3),(2,2,0),(0,6,5)]),(1,[(2,3,0),(1,5,2)]),(5,[(0,4,3),(2,0,0),(0,6,2)]),(6,[(0,4,2),(2,4,0)]),(6,[(0,4,2),(2,5,0)]),(1,[(0,4,3),(1,5,2),(1,4,3)]),(5,[(0,2,3),(1,5,1),(1,2,3)]),(0,[(1,4,3)]),(1,[(0,4,3),(1,5,2),(0,4,0)]),(7,[]),(5,[(0,2,3),(1,5,1),(0,2,0)]),(0,[(0,4,0)]),(0,[(2,4,0)]),(1,[(0,4,3),(1,5,2),(2,4,0)]),(5,[(0,2,3),(1,5,1),(2,2,0)]),(5,[(2,2,0)]),(10,[(2,1,0)]),(1,[(0,4,3),(1,5,2),(2,3,0)]),(5,[(0,2,3),(1,5,1),(2,3,0)]),(0,[(2,3,0)]),(1,[(0,4,3),(1,5,2),(2,0,0)]),(5,[(0,2,3),(1,5,1),(2,0,0)]),(0,[(2,0,0)]),(7,[(0,4,0),(2,4,0)]),(5,[(0,2,3),(1,2,3),(2,5,0)]),(1,[(0,4,3),(1,4,3),(2,5,0)]),(1,[(0,4,3),(1,4,3),(2,2,0)]),(5,[(0,2,3),(1,2,3),(2,1,0)]),(1,[(0,4,3),(1,4,3),(2,0,0)]),(5,[(0,2,3),(1,2,3),(2,0,0)]),(7,[(0,4,0),(2,5,0)]),(10,[(0,1,3)]),(5,[(0,2,3),(0,2,0),(2,5,0)]),(1,[(0,4,3),(0,4,0),(2,5,0)]),(1,[(0,4,3),(0,4,0),(2,4,0)]),(5,[(0,2,3),(0,2,0),(2,2,0)]),(1,[(0,4,3),(0,4,0),(2,3,0)]),(1,[(0,4,3),(0,4,0),(2,2,0)]),(5,[(0,2,0),(2,1,0)]),(5,[(0,2,3),(0,2,0),(2,1,0)]),(5,[(0,2,3),(2,5,0),(0,6,3)]),(1,[(0,4,3),(2,5,0),(0,6,3)]),(5,[(0,2,3),(2,5,0),(2,2,0)]),(1,[(0,4,3),(2,5,0),(2,3,0)]),(5,[(2,1,0)]),(5,[(0,2,3),(2,5,0),(2,1,0)]),(1,[(0,4,3),(2,5,0),(2,2,0)]),(5,[(0,2,3),(2,5,0),(2,0,0)]),(1,[(0,4,3),(2,5,0),(2,0,0)]),(1,[(0,4,3),(2,4,0),(1,6,0)]),(6,[(2,4,0),(1,5,0)]),(5,[(0,2,3),(2,2,0),(1,6,0)]),(7,[(0,4,0)]),(1,[(0,4,3),(2,4,0),(2,3,0)]),(1,[(0,4,3),(2,4,0),(2,2,0)]),(5,[(0,2,3),(2,2,0),(2,1,0)]),(1,[(0,4,3),(2,4,0),(2,0,0)]),(5,[(0,2,3),(2,2,0),(2,0,0)]),(1,[(0,4,3),(2,3,0),(2,2,0)]),(1,[(0,4,3),(2,3,0),(2,0,0)]),(1,[(0,4,3),(2,2,0),(2,0,0)]),(5,[(2,1,0),(2,0,0)]),(5,[(0,2,3),(2,1,0),(2,0,0)]),(1,[(0,4,3),(2,0,0),(0,6,4)]),(5,[(0,2,3),(2,0,0),(0,6,2)]),(1,[(1,4,3),(1,5,2)]),(5,[(1,2,3),(0,4,5),(1,6,1)]),(5,[(1,2,3),(0,4,5)]),(5,[(1,2,3),(0,4,5),(1,6,0)]),(10,[(1,1,3),(0,4,5)]),(5,[(1,2,3),(0,4,5),(0,2,0)]),(5,[(1,2,3),(0,4,5),(2,6,0)]),(5,[(1,2,3),(0,4,5),(2,2,0)]),(1,[(1,4,3),(2,2,0)]),(5,[(1,2,3),(0,4,5),(2,1,0)]),(1,[(1,4,3),(2,0,0)]),(5,[(1,2,3),(0,4,5),(2,0,0)]),(6,[(1,4,2),(2,4,0)]),(1,[(1,4,3),(2,4,0),(2,2,0)]),(7,[(2,4,0),(2,2,0)]),(5,[(1,2,3),(2,2,0),(2,1,0)]),(1,[(1,4,3),(2,4,0),(2,0,0)]),(5,[(1,2,3),(2,2,0),(2,0,0)]),(1,[(1,4,3),(2,0,0),(0,6,4)]),(5,[(1,2,3),(2,0,0),(0,6,2)]),(1,[(1,4,2),(0,4,0),(0,3,5)]),(5,[(1,2,1),(0,2,0),(0,3,5)]),(1,[(1,4,2),(0,4,0),(2,3,0)]),(5,[(1,2,1),(0,2,0),(2,3,0)]),(1,[(1,4,2),(0,3,5),(0,5,0)]),(1,[(1,4,2),(0,5,0)]),(5,[(1,2,1),(0,5,0)]),(5,[(1,2,1),(0,3,5),(0,5,0)]),(1,[(1,4,2),(0,3,5),(2,4,0)]),(5,[(1,2,1),(0,3,5),(2,2,0)]),(5,[]),(5,[(1,2,1),(0,3,5),(2,6,0)]),(1,[(1,4,2),(0,3,5),(2,6,0)]),(1,[(1,4,2),(0,3,5),(2,3,0)]),(1,[(1,4,2),(0,3,5),(2,0,0)]),(5,[(1,2,1),(0,3,5),(2,0,0)]),(5,[(1,2,1),(1,3,0),(0,4,6)]),(8,[(1,1,2)]),(5,[(1,2,1),(1,3,0),(0,5,6)]),(5,[(1,2,1),(2,2,0)]),(5,[(1,2,1),(2,5,0)]),(1,[(1,4,2),(0,5,0),(2,3,0)]),(5,[(1,2,1),(0,5,0),(2,3,0)]),(1,[(1,4,2),(2,4,0)]),(6,[(2,4,0),(2,2,0)]),(5,[(1,2,1),(2,2,0),(2,3,0)]),(1,[(1,4,2),(2,4,0),(2,3,0)]),(7,[(2,4,0),(2,0,0)]),(1,[(1,4,2),(2,4,0),(2,0,0)]),(6,[(2,4,0),(2,0,0)]),(5,[(1,2,1),(2,2,0),(2,0,0)]),(1,[(1,4,2),(2,3,0),(1,6,1)]),(5,[(1,2,1),(2,3,0)]),(5,[(1,2,1)]),(1,[(1,4,2),(2,5,0)]),(5,[(1,2,1),(2,3,0),(2,5,0)]),(2,[(2,3,0),(1,5,1)]),(1,[(1,4,2),(2,3,0),(1,6,2)]),(1,[(1,4,2),(2,3,0),(1,6,5)]),(1,[(1,4,2),(2,3,0),(2,5,0)]),(1,[(1,4,2),(2,3,0),(2,0,0)]),(5,[(1,2,1),(2,3,0),(2,0,0)]),(7,[(2,4,0),(1,5,2)]),(5,[(1,2,1),(2,5,0),(2,0,0)]),(1,[(1,4,2),(2,5,0),(2,0,0)]),(6,[(2,0,0),(0,5,4)]),(5,[(1,2,1),(2,0,0),(0,6,2)]),(7,[(1,4,2)]),(5,[(1,2,1),(2,0,0),(0,6,5)]),(1,[(0,4,0),(1,3,2),(0,4,6)]),(5,[(0,2,0),(1,3,1),(0,2,6)]),(10,[(1,3,2)]),(1,[(0,4,0),(1,3,2),(2,4,0)]),(5,[(0,2,0),(1,3,1),(2,2,0)]),(1,[(0,4,0),(2,4,0),(1,6,2)]),(5,[(0,2,0),(2,2,0),(1,6,1)]),(6,[(0,4,0),(2,4,0)]),(5,[(0,2,0),(2,2,0),(2,1,0)]),(1,[(0,4,0),(2,4,0),(2,2,0)]),(1,[(0,4,0),(2,4,0),(1,6,3)]),(5,[(0,2,0),(2,2,0),(1,6,3)]),(5,[(0,2,0)]),(5,[(0,2,0),(2,3,0),(2,1,0)]),(5,[(1,2,0),(1,3,1),(0,4,6)]),(5,[(1,3,1),(0,4,5)]),(1,[(1,4,0),(1,3,2),(0,6,5)]),(5,[(1,2,0),(1,3,1),(0,6,5)]),(5,[(1,2,0),(2,2,0)]),(1,[(1,4,0),(0,3,5),(2,4,0)]),(5,[(1,2,0),(0,3,5),(2,2,0)]),(5,[(1,2,0),(0,3,5),(2,6,0)]),(1,[(1,4,0),(0,3,5),(2,6,0)]),(1,[(1,4,0),(0,3,5),(2,3,0)]),(5,[(1,2,0),(0,3,5),(2,3,0)]),(1,[(1,4,0),(0,3,5),(2,2,0)]),(5,[(1,2,0),(0,3,5),(2,1,0)]),(1,[(1,4,0),(2,4,0)]),(5,[(1,2,0),(2,2,0),(2,3,0)]),(1,[(1,4,0),(2,4,0),(2,3,0)]),(6,[(1,4,0),(2,4,0)]),(1,[(1,4,0),(2,4,0),(2,2,0)]),(5,[(1,2,0),(2,2,0),(2,1,0)]),(1,[(1,4,0),(2,3,0),(1,6,1)]),(5,[(1,2,0),(2,3,0)]),(1,[(1,4,0),(2,3,0),(2,2,0)]),(5,[(1,2,0),(2,3,0),(2,1,0)]),(5,[(1,3,1),(0,4,5),(1,6,2)]),(5,[(1,3,1),(0,4,5),(1,6,0)]),(5,[(1,3,1),(0,4,5),(2,6,0)]),(5,[(1,3,1),(0,2,5),(2,6,0)]),(1,[(1,3,2),(0,4,5),(2,6,0)]),(1,[(1,3,2),(0,4,5),(2,4,0)]),(5,[(1,3,1),(0,2,5),(2,2,0)]),(1,[(1,3,2),(0,4,5),(2,0,0)]),(5,[(1,3,1),(0,2,5),(2,0,0)]),(5,[(1,3,1),(2,2,0),(0,6,3)]),(1,[(1,3,2),(2,4,0),(0,6,3)]),(6,[(2,4,0),(0,5,2)]),(1,[(1,3,2),(2,4,0),(1,6,0)]),(5,[(1,3,1),(2,2,0),(1,6,0)]),(1,[(1,3,2),(2,4,0),(1,6,2)]),(5,[(1,3,1),(2,2,0),(1,6,1)]),(1,[(1,3,2),(2,4,0),(2,0,0)]),(5,[(1,3,1),(2,2,0),(2,0,0)]),(1,[(1,3,2),(2,0,0),(0,6,4)]),(5,[(1,3,1),(2,0,0),(0,6,2)]),(5,[(1,3,0),(0,4,5),(2,2,0)]),(5,[(1,3,0),(0,4,5),(2,1,0)]),(5,[(1,3,0),(0,2,5),(2,6,0)]),(5,[(1,3,0),(0,2,5),(2,2,0)]),(5,[(1,3,0),(0,2,5),(2,1,0)]),(5,[(2,2,0),(1,5,1)]),(1,[(1,3,0),(2,4,0),(2,2,0)]),(5,[(1,3,0),(2,2,0),(2,1,0)]),(5,[(1,1,0),(0,2,5),(2,2,0)]),(5,[(1,1,0),(0,3,5),(2,2,0)]),(1,[(1,2,0),(2,4,0),(2,3,0)]),(5,[(1,1,0),(2,2,0),(2,3,0)]),(1,[(2,4,0),(0,5,3),(1,6,2)]),(7,[(2,4,0),(0,5,0),(1,6,2)]),(1,[(2,4,0),(0,5,3),(2,3,0)]),(5,[(2,2,0),(0,5,3),(2,1,0)]),(1,[(2,4,0),(0,5,3),(2,2,0)]),(5,[(2,2,0),(0,5,3),(2,0,0)]),(1,[(2,4,0),(0,5,3),(2,0,0)]),(1,[(2,4,0),(1,5,3),(1,5,0)]),(5,[(2,2,0),(1,5,3),(1,5,0)]),(5,[(2,2,0),(1,5,3),(0,4,6)]),(1,[(2,4,0),(1,5,2),(1,5,0)]),(5,[(2,2,0),(1,5,1),(1,5,0)]),(2,[(0,3,1)]),(1,[(2,4,0),(1,5,2),(0,3,6)]),(5,[(2,2,0),(1,5,1),(0,3,6)]),(1,[(2,4,0),(1,5,2)]),(5,[(2,2,0),(1,5,1),(2,3,0)]),(1,[(2,4,0),(1,5,2),(2,3,0)]),(1,[(2,4,0),(1,5,2),(2,0,0)]),(5,[(2,2,0),(1,5,1),(2,0,0)]),(7,[(2,4,0),(0,5,0)]),(7,[(2,0,0)]),(7,[(2,2,0)]),(1,[(2,4,0),(2,2,0),(2,0,0)]),(5,[(2,2,0),(2,1,0),(2,0,0)]),(6,[(2,4,0),(0,5,2),(1,6,0)]),(5,[(2,2,0),(0,5,3),(1,6,0)]),(1,[(2,4,0),(1,5,3),(2,2,0)]),(5,[(2,2,0),(1,5,3),(2,1,0)]),(1,[(2,4,0),(1,5,3),(2,0,0)]),(5,[(2,2,0),(1,5,3),(2,0,0)]),(5,[(2,2,0),(1,5,0),(0,3,6)]),(1,[(2,4,0),(2,3,0),(1,6,5)]),(5,[(2,2,0),(2,3,0),(1,6,5)]),(1,[(2,4,0),(2,3,0),(1,6,0)]),(5,[(2,2,0),(2,3,0),(1,6,0)]),(1,[(2,3,0),(1,5,1),(0,4,6)]),(3,[(0,4,1)]),(5,[(2,3,0),(0,2,5)]),(3,[(1,4,1)]),(1,[(2,3,0),(1,5,1),(1,4,6)]),(5,[(0,2,3),(2,3,0)]),(1,[(2,3,0),(1,5,1),(1,2,6)]),(3,[(1,2,1)]),(5,[(2,3,0),(0,1,3)]),(1,[(2,3,0),(1,5,1),(1,6,0)]),(5,[(2,3,0),(1,5,0)]),(5,[(2,3,0),(0,0,3)]),(1,[(2,3,0),(1,5,4),(1,5,2)]),(5,[(2,3,0),(1,5,2),(1,5,1)]),(1,[(2,3,0),(1,5,4),(0,6,2)]),(1,[(2,3,0),(1,5,4),(0,6,0)]),(5,[(2,3,0),(2,1,0),(2,0,0)]),(5,[(2,1,0),(2,0,0),(0,6,2)]),(5,[(0,4,3),(0,5,2)]),(7,[(0,3,0)]),(6,[(0,3,2)]),(5,[(0,4,3),(1,5,0)]),(5,[(0,4,3),(1,2,1)]),(5,[(0,4,3),(1,2,0)]),(5,[(0,4,3),(1,1,0)]),(1,[(0,4,3),(1,5,2)]),(6,[(0,4,2)]),(5,[(0,2,3),(1,5,1)]),(5,[(0,2,3)]),(1,[(0,4,3),(1,5,0)]),(5,[(0,2,3),(1,5,0)]),(5,[(0,2,3),(1,2,3)]),(1,[(0,4,3),(1,4,2)]),(5,[(0,2,3),(1,2,1)]),(10,[(1,1,2)]),(1,[(0,4,3),(0,4,0)]),(5,[(0,2,3),(0,2,0)]),(1,[(0,4,3),(1,4,0)]),(5,[(0,2,3),(1,2,0)]),(1,[(0,4,3),(1,2,0)]),(5,[(0,2,3),(1,1,0)]),(1,[(0,4,3),(2,5,0)]),(5,[(0,2,3),(2,5,0)]),(5,[(0,2,3),(2,2,0)]),(1,[(0,4,3),(2,2,0)]),(5,[(0,2,3),(2,1,0)]),(1,[(0,4,3),(2,0,0)]),(5,[(0,2,3),(2,0,0)]),(1,[(1,4,3),(0,4,0)]),(5,[(1,2,3),(0,2,0)]),(1,[(1,4,3),(2,4,0)]),(5,[(1,2,3),(2,2,0)]),(5,[(1,2,3),(2,1,0)]),(5,[(1,2,3),(2,0,0)]),(1,[(1,4,2),(0,4,0)]),(6,[(0,4,0)]),(5,[(1,2,1),(0,2,0)]),(1,[(1,4,2),(0,3,5)]),(5,[(1,2,1),(0,3,5)]),(1,[(1,4,2),(1,3,0)]),(5,[(1,2,1),(1,3,0)]),(7,[(1,4,2),(2,4,0)]),(6,[(2,2,0)]),(7,[(1,4,2),(2,5,0)]),(1,[(1,4,2),(2,0,0)]),(6,[(2,0,0)]),(5,[(1,2,1),(2,0,0)]),(1,[(0,4,0),(1,3,2)]),(5,[(0,2,0),(1,3,1)]),(1,[(1,4,0),(1,3,2)]),(5,[(1,2,0),(1,3,1)]),(5,[(1,3,1)]),(6,[(1,4,0)]),(1,[(1,4,0),(2,2,0)]),(5,[(1,2,0),(2,1,0)]),(1,[(1,3,2),(0,4,5)]),(5,[(1,3,1),(0,2,5)]),(1,[(1,3,2),(2,4,0)]),(5,[(1,3,1),(2,2,0)]),(1,[(1,3,2),(2,0,0)]),(5,[(1,3,1),(2,0,0)]),(1,[(1,3,0),(2,4,0)]),(5,[(1,3,0),(2,2,0)]),(1,[(1,3,0),(2,2,0)]),(5,[(1,3,0),(2,1,0)]),(1,[(1,2,0),(2,4,0)]),(5,[(1,1,0),(2,2,0)]),(5,[(1,1,0),(2,3,0)]),(5,[(2,2,0),(1,5,3)]),(1,[(2,3,0),(1,5,0)]),(5,[(0,4,3)]),(5,[(1,2,3)]),(1,[(1,4,2)]),(1,[(1,3,2)]),(1,[(2,2,0)]),(1,[(2,0,0)]),(5,[(2,0,0)])]
def s37_t : TabsA := (s37_C.map (mkCutA s37_Z),[[]],[4,6,8,9,12,20,21,24,28,29,34,35,36,38,41,43,44,46,47,50,53,54,55,56,58,61],[0,2,5,7,10,11,13,14,15,16,17,22,23,26,30,31,32,33,37,39,45,48,49])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsPA s37_R s37_T s37_t := mkTabsPA (cutsGoodA s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [16,64,256,512,4096,1048576,2097152,16777216,268435456,536870912,17179869184,34359738368,68719476736,274877906944,2199023255552,8796093022208,17592186044416,70368744177664,140737488355328,1125899906842624,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,2305843009213693952]
def s37_QM : List Nat := [1,4,32,128,1024,2048,8192,16384,32768,65536,131072,4194304,8388608,67108864,1073741824,2147483648,4294967296,8589934592,137438953472,549755813888,35184372088832,281474976710656,562949953421312]
def s37_C16 := toC16 s37_t.cuts
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfgA s37_R s37_T s37_E s37_t 715 8388607 26 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,34359742464]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s37_PM s37_QM s37_C16 := mkDagCfgA s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[4,131,6,60,10,25,145,47,66,221,218,112,191,129,203,388],[62,190,395,144,16,64,140,106,65,31,208,394,429,23,215,11],[56,41,103,117,96,155,317,2,75,474,186,212,230,3,149,295],[391,22,26,160,48,97,98,237,240,45,210,286,491,167,204,597],[638,644,269,272,303,431,138,174,197,458,488,575,39,151,132,199],[146,277,136,205,283,373,374,378,37,73,236,239,294,358,423,496],[659,661,493,561,5,58,166,81,506,582,24,49,258,300,409,660],[44,46,101,104,246,288,306,380,646,695,34,35,51,57,171,249],[250,260,290,345,352,382,497,603,19,43,50,61,148,287,292,511],[547,604,699,703,76,185,299,304,309,312,359,383,637,643,675,32],[40,42,69,177,187,297,307,362,410,520,521,605,618,636,645,676],[680,716,723,724,74,729,99,109,750,285,402,484,528,570,640,662],[664,673,0,717,38,725,727,728,732,738,744,748,749,764,765,767],[786,787,798,799,802,803,231,325,398,487,509,513,525,540,591,606],[623,653,683,696,704,715,720,721,722,726,86,731,735,737,758,759],[760,763,771,774,775,776,788,789,209,797,800,806,807,261,845,452],[454,481,585,587,663,665,668,693,18,36,719,59,730,733,734,736],[743,746,757,762,768,770,773,168,777,178,779,780,781,782,785,793],[795,796,805,808,809,810,811,819,820,832,844,293,368,446,483,654],[682,685,697,700,20,21,52,53,54,55,63,78,741,742,745,107],[747,751,752,754,755,761,766,769,772,778,783,784,792,202,794,812],[813,821,245,830,254,255,256,840,841,846,276,311,375,401,440,469],[514,515,559,562,596,613,624,627,684,689,691,694,701,706,710,718],[756,157,179,790,791,801,804,814,816,818,826,827,831,836,839,842],[843,847,849,851,852,858,859,860,869,880,883,894,895,907,371,377],[959,963,964,417,1035,1073,498,1107,531,589,592,593,598,619,649,672],[690,707,708,14,15,33,91,100,739,740,114,753,122,133,163,192],[195,206,815,817,824,825,829,837,838,265,267,848,850,856,861,863],[864,305,868,872,876,878,879,886,901,902,910,911,912,913,925,943],[944,376,952,960,962,965,966,985,986,989,995,381,1011,1012,1013,1015],[1025,1027,1028,1029,1030,1031,428,430,1033,1042,1043,1044,451,470,1066,495],[1076,522,1106,1114,1123,546,602,622,628,635,639,666,669,711,712,189],[822,823,242,828,833,835,270,853]]
def s37_d_5 : List (List Nat) := decSt W_tab 289 [0x13bcc4d330,0xb6fcd6676,0x13bcc760d3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelNA s37_T 5 s37_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelNA_nil s37_T 4) rfl rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_5 : 3 = s37_d_5.length := by decide +kernel
def s37_d_6 : List (List Nat) := decSt W_tab 289 [0xd666d565ce6,0xd66593206be,0xd6640be0799,0xe7adb39f729,0xd6640bf5375,0xd66422fa2d7,0xa330ea1b7417,0xcdc70abb1fa,0x772c81edfc5,0x772ec1693d3,0x758e848b01e,0x24b24d0ee121,0xcdc4b60fe50,0x24b24d0ef324,0x772c81c44a0,0x772c807ef49,0x24b24d2ebd6f,0x772c80e3fe1,0x100b885184a31,0x24b24d2ec312,0x772ec06004e,0xcdc70aa660f,0x24b2360c899a,0x7572d292f7c,0xd6640be199c,0x1dcbea4adbae4,0xcdc70aa7812,0xaa8b526d76dd,0x24b23620defd,0x758e5578499,0x758ce631fe2,0x79d03f2174d,0x24b266f475e8,0x24b237832cf6,0x75735ba7dd8,0x758d5841b7a,0xcdcfc4022af,0xcdc34450a00,0x83a8f5cc131,0x100b86cabee48,0x100b86e1c3daa,0xcdc34450953,0x79d03f87450,0xaa8b53e55d1b,0x24b266f47b8b,0x24b23eb22d59,0xcddaa4f478b,0xcdc35b1ff8f,0x7572e88212f,0xcdc34a72a92,0x7572d7d4c32,0x7572d15249b,0xce9484a41b3,0xce9481f3550,0xcea1496473e,0xce948745017,0x7572d2c0428,0x757486d9f7b,0x7572d2c2848,0x165b9632e903,0x16026bb252f3,0x165b97ba16ea,0xe80dbc66756,0x24b2349ae224,0x24b2349b2d87,0x7572d6a2e63,0x7572d1513ac,0x7572d3c4d4b,0xb6fff16a7,0x79d0564f451,0xce93150c404,0xce933fe84c3,0x160243552f63,0x24b2349ae244,0x24b2360cac99,0x24b2360c7a50,0x7572d50b15b,0xce9315c39f2,0x24bf34595dd4,0x24bf654159ed,0x24bf35cc3e3b,0xce9803b04d8,0x160241e4c4f6,0xce95c471847,0x16026b9dc2e7,0xcdc38936e57,0xce9803ed8bf,0x16024636fcbd,0x75db20424fe,0xce96ef6060b,0xb6fff18ea,0x79d0846d954,0x758d1338559,0xaa8b5833c21f,0xce936e069c6,0x160246371466,0x24b2349b51a7,0x24b2364860dc,0x24b2360f07f3,0xcdc34bcd4e3,0x7572d92f683,0xce9315c3c35,0xce9315d8276,0x24bf332b53a3,0x24bf345beb77,0x24bf65415c30,0x24bf38ae233e,0x15e480f8ec2b9,0xce93119f7bb,0x15e480f9296a0,0xce9311e9ce2,0xce9803b4d17,0xd25985ea13a,0x165ca8fcc7cf,0xce9328b8d5f,0x165b9632d6fe,0xce93119f57c,0xcea1814ed7c,0x1291be4ef7157,0xce9328b8d61,0xcea4b16bb02,0xce932140904,0xce93119f7c2,0xce9311ad323,0xce9805ff7f2,0xce98060275c,0xce95d10a067,0x16026c689142,0xce9313eecfd,0xce95c7a114e,0x16026bd0bbee,0xce9313f349d,0xce932179145,0xce9313fa21e,0xce93267db44,0xce95c448af2,0xb6fcad8d3,0x16026b9b3550,0x16026b9b35fe,0xce9809067de,0xd25985fe9c1,0x165ca8fe1056,0xce933fe6dc6,0x165b97a5b765,0xce9311c13c3,0xce933fe6dc8,0xcea4b180389,0xce93217dbc7,0xce9311ea4c9,0xce932164d4a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelNA s37_T 6 s37_d_6 := levelStepA_fast (nl := 3) (nx := s37_x_5) (decHints s37_P 33 [0xcfa98d98d50d0edbd880b100c88a9d,0xb05ba9da9d250d0eb9dc3d98d100c0b1,0x900c98d3b50d02]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_x_6 := toC16 s37_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_6 : 150 = s37_d_6.length := by decide +kernel
def s37_d_7_0 : List (List Nat) := decSt W_tab 289 [0xe852784ef63c5,0x8ee6ced42e902,0xe852784ef5097,0xe852784f096db,0x8ee6ced42da5d,0xe84b0f48efa22,0xe84957a9726b9,0xe84971a60c33b,0x8496a041cb21b,0x86893d0f7977f,0x84969fe61d3d2,0x8496b9e2b7056,0x84b4100c51df8,0xe84b0f4797974,0x86893d0e72a3a,0x296d2d62d904ce,0x296d2d62df8811,0xe84956250e24b,0xe8497021a7ecd,0x84969ebd66dad,0xe84ce309ff743,0xe8498a1e41eb1,0x8496b8ba00d91,0x84b40ee39bc53,0x84969e47c3f16,0xe8495599c4043,0xe84c7b1785212,0xe8495599be51e,0xe84c7b178525b,0x8823f33f3da38,0x8823f33f44b0a,0xe84c7b178520d,0xe84c7b178397f,0xe84c7b1958911,0xe8495599be53d,0x8823f33f3da33,0xe8495599c56d7,0x8496a043381e8,0x8496a049c02ba,0xe8495599bede5,0xe8495599bea87,0xe8495598a132f,0xe84971a6ad123,0x8496a0426c003,0x86893f08787d0,0x8496a041c9cab,0x8498f3fa9bbc7,0x84b64a2436969,0xe857bf9e31533,0xe857bf9e4610f,0x94dc4f47a1f11,0x86893f106e4e2,0x8496a049bf9bd,0x8498fcf71cd19,0x84b65320b7abb,0xe84b0f48efa0d,0xe84b0f48effa5,0xe84b0f472f657,0x86893f087792b,0xe8495599be50e,0xe8495599bf6e0,0xe8495597fed92,0xe84971a60ab86,0x8496a041c9a66,0xe84957a9d5f9c,0xe84971a66fc1e,0x8496a0422eafe,0xd6640be078e,0xe84955af6de8e,0xe8496fac07b10,0x84969e47c69f0,0xe84ce30bbfb14,0xe84bc55dd3cc2,0x8498f3f992ba2,0x84b64a232da64,0x8496a041c8e07,0x8496a041c8ef4,0x84969e48d01fb,0xe8495598036b8,0xe8495597fe1e3,0xe849559e71b70,0xe84955b576ad4,0x84969e4dcf636,0x8823f33d7e4f2,0x8823f33eec6ca,0x84969e48cac9a,0xe86455f8ae3a4,0xe84c7b1784b47,0x8823f33d7e2ad,0x296d5fbad15d06,0xe84c7b1783d08,0xe84c7d56fff55,0xe8646ff5485c8,0x296d5fbad162a9,0xe84c7b17fe223,0xe849559863e4f,0x8823f33de3345,0xe84955af69113,0x84969e47c93b5,0x8823f33d7d64e,0xe86489f1e1ca6,0xe84b0f4736271,0xe849559804d4c,0xe8495597fe1e7,0xe84955a009884,0xe84955b70e7e8,0xe8496fb3a846a,0x82740bdb04bd73,0x82740bdb04c30b,0x82740bc290d046,0x82740bc40265ec,0x82740bc2986722,0x82740bc408b684,0xe84bf92882abf,0xe84bf92883057,0x84969e48caf9d,0x84969e48cac3f,0x84969fe658275,0xe8495598a1325,0xe8495598a1f90,0xe8495597fed5c,0xe8495598a1f52,0xe8496fac40b38,0x84969e47ffa18,0xe84955af6a1ad,0xe8496fac03e1a,0x84969e47c2cfa,0x296d2d62d90811,0xe8495598a4b5b,0x296d2d62e336b4,0xe84970642a4d0,0x84969effe93b0,0x84969e47fedb9,0x9081851aa59e6,0x866be6cd6b883,0xe849559b6a832,0xe849559b6adca,0xe8495597fe133,0x86767554ca2f7,0xe8495597fe1a5,0xe8495597fee10,0xe84af54a81fb8,0xe8495597fed81,0x866be6cd6b63e,0xe84af54afb694,0x866be6cdd06d6,0xe84955af690dd,0xe8495598109c8,0x84969e47c56bf,0x866be6cd6a9df,0x866be6cd6aa53,0x86893d0f7976a,0x772c807f182,0x86893d0f7975d,0x772c81ed35a,0x84969e48cac6b,0x84969fe61bc1d,0x84b4100c50643,0x84969e48cb8d6,0x84969e48cb898,0x7572d2bca95,0x758ce65b67b,0x84969e48ce4a1,0x8773ee43dd321,0x8496b9e2b49f4,0x84b4100c4f796,0x84969fea16864,0x8773ee454b504,0x75748710ed1,0x758e83aab53,0x4ca2dbc85275d9,0x4ca2dbc8527b71,0xe849559e1fcd4,0xe849559e2026c,0xe8495597fe158,0xe8495597fe1a6,0xe8495597fee11,0x4ca2dbafde88ac,0x4ca2dbb1501e52,0x4ca2dbafe61f88,0x4ca2dbb1566eea,0xe84b0f472f64d,0xe84b0f47961bf,0x86893d0e71285,0xe84b0f47302b8,0xe84b0f473027a,0xcdc4b4121f7,0x772c807ef3d,0xe84b0f4732e83,0xe84b1186ab688,0x296d48fdcc19dc,0x24b24d0ee116,0x86893d0e703d8,0xe84b0f4795380,0xe84b0f4b90e06,0xcdc4b60f1e5,0x2972b281054ca0,0x24b24d0ee6b9,0x772c80e3fd5,0x772c807e2de,0x7a2c7a849cc542,0xe8495598683e0,0xe8496fac06fc6,0x84969e47c5ea6,0xe84955980195e,0x296d2d62d904b9,0xe849559c60541,0x296d2d62df705c,0xe849701ffbb78,0x84969ebbbaa58,0x84b40ee1ef8fe,0x84969e47c2761,0xe864d7e7af234,0xe8495599488ab,0xe8496face7491,0x84969e48a6371,0xe8495597fed62,0xe84bdf2be8e3e,0x296d2d62d91117,0x24b2349ae1f1,0xe8496face2e93,0x84969e48a1d73,0xe8495599442f5,0xe8495599442c5,0xe84bdf2bea041,0x2972b2689159db,0x24b2349af3f4,0xcdc34530dd0,0x7572d292f70,0x758ce631fd6,0x7572d14da19,0x296d2d62d93d20,0xe84955b36483a,0xe8496faffe4bc,0x84969e4bbd39c,0xcdc70aa6604,0xe8496fac044e0,0x84969e47c33c0,0x296d55fc17b200,0xe849559c0da2f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_0 : LevelNA s37_T 7 s37_d_7_0 := levelStepA_fast (nl := 150) (nx := s37_x_6) (decHints s37_P 450 [0xcb000110cdbdab0081b7a7a86b07a840,0xd3b225dc9888888b10c0850bb7a88888,0x84d281b42d8842db9d881ed035d35d98,0xfbd34d82ed7b9dc0d98d71bdbd8811d2,0x6d0f0f0e0f7a110cfbd045debd26d2ed,0x23ed000d3d4c988a00a0da0d2b45d2b2,0xd5a8a0303057a32d988db7c90bd7f835,0x221f42d8c9d070cd80a48a0009b74555,0xd7f0a7d88b3eda7d888340c007a3b11d,0x40c2840c2b8d2892740c35d88b3eda8d,0x2b13dc6d42d00d42d88840c222a8d028,0x31f3edd40cd9dc6dc9d75ad40ca8dc9d,0xd826d740cf40c9ad9d9a05a9a9a3bc8d,0x2f3d2050c22c6d07050c28922213d2b8,0xcd1cd88350cc91a250c22d9d0722250c,0xd2cd48a36d850c850c36d750c82ba8d2,0xd0db9aa50c9aa50c9a950c8d8d850c36,0x20f3de7f2f3d5bb8dc93cda50c9a9ad8,0xd21f2c50c0ad00e7f89f3d891cd89e7f,0xc50dc9e9d6b50d21f50dd50c6ed50d5e,0xde7f89f3df9d35d89e7fe7f6ed4cdd50,0xf50c08e50c22d8d042e50ce50c4cd20a,0x550c42d7ed5888ca5f50c000b4ed35d0,0x7f5cd00d00d5f7f1cdeb5af7f500dc9d,0xff9d2bca00de9d88881ad5ad9d5cd5af,0x3bd0da4d8ed2cd1adf7f8ed00d742df7,0xcd8d5be0db4dc9d2ad8a4dc91a8660c,0xa7be8d71f9a61f960c2adb4df95aaa96,0x542de60c4ede60c58c60c9a2ad05a1a9,0xc850d77ed0e50d7a778e60c61ff8d1ad,0x73cd9ed045d399edf60]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_1 : List (List Nat) := decSt W_tab 289 [0xe84bdf2bfda1a,0x8773ee43dc47c,0x296d2d644fb113,0x296d2f04194d95,0x84969e47c18b4,0x24b2349c2dcd,0x24b2360c7d2f,0xe84ce309ff721,0xe8498a1b8ca0f,0x8496b8b74b8ef,0x84b40ee0e67b1,0x7572d1b2ab1,0xe8578ba4fe1c9,0xcdcfc387f68,0x100b86ca44b01,0xe8495622609d7,0xe849701efa659,0x84969ebab9539,0xe849559c5f8ee,0x296d2d631f1ca3,0xe8495aa179b1d,0xe849749e1379f,0x8496a339d267f,0xe84db2eeb94e8,0xcdc70aa6ba7,0xaa8b526d6a72,0xe849701ef4543,0x84969ebab3423,0x296d55fc17b7a3,0xe849559c0dfd2,0xe84bdf2c6371d,0x8773ee444217f,0xe849559c22613,0x2972b26898f0b7,0x2972b26a094019,0x296d2d62e08f1a,0x296d2d631b49e0,0x24b234a28ad0,0x24b23612da32,0xcdc6526aa5e,0xcdc3ce45c2c,0x75735ba7dcc,0x758d5841b6e,0x7572e8b7d75,0x758ce551b17,0x8791446ee5f42,0x296d579be14e7e,0x296d579be150c1,0xe84bf928c00db,0x8791446d9fc5d,0x8791446d76ec6,0xe84955afa5f51,0xe84955af2cf3e,0xcdc32ce59a6,0xe84c954265ef6,0x8499c3de24dd6,0x866be6ce0d884,0x84969fe5deeff,0x8496b9e278b83,0x84b4100c13925,0x84988cbf15e79,0x84b5e2e8b0c1b,0xe8495a45003f5,0xe84db305d2739,0xc087480d7eca64,0xe857f397796c3,0xe84989d7ee433,0x8496b873ad313,0xe8495a44ffd42,0xe8495a5c04ca3,0x296d2d62d9015b,0x296d2d62dba33e,0xe8496fdb52c9a,0x84969e7711b7a,0xe84989d7ecc7e,0x8496b873abb5e,0x84b40e9d46a20,0x84969e4785a43,0x296d2d645382b5,0x296d2f041d1f37,0x84969effac0f9,0x296d55fc17bb05,0xe8495a45a2f38,0xe8495a5ca7e99,0x296d2daf23a266,0x296d2d6fce5958,0x296d2f0f97f5da,0xe84a59bb4bff4,0x849788570aed4,0x84b4de80a5d96,0x8496b8fc460dd,0x84b40f25e0f9f,0xe85e24c80d036,0xe849559801397,0x1ac847878e28217,0x7572d14dc94,0xcdc32cd6d49,0xcdc343f02ef,0x7572d15248f,0xcdc347d1c31,0x7572d533dd1,0x7572d14ff5a,0x84969e48ca91e,0x9081851aa5612,0x8496a22530e0d,0xe849559826b73,0xe849598d00fce,0x8496a22559b30,0xe84955af31957,0x84969e478a4b9,0x8496a22530d99,0xe84af54a865b6,0xe84955980337f,0xe85a2f4c9c380,0xe8495597fde89,0xe935a69757cf2,0xe84af8706be14,0xe935a697950d9,0x866be712b6bda,0xf050042c26f38,0xe94410b4a4a3d,0xffab1c82e5b6e,0xe93406e4d4abb,0xce9484a3f70,0xcea5c592d4d,0xf050042c3b7bf,0xe94410b4b92c4,0xffab1c82fa3f5,0xe93406fc02b22,0x8496b8727d843,0x866be6e4986e3,0x866be6e498757,0x8496a984c8cc1,0x7572d14dc85,0x84969e48cc987,0x7572d2bdb84,0x84969e48ca922,0x84969fea3f183,0x84969fea3f1db,0x7572d2bbb1f,0x868bc6a378d32,0x8496a2dd59a9a,0x8773ee5c50105,0x18d88c6074bed2,0x18d88e1a0f8d39,0x84d338884271a,0x7572d2bed94,0x8496a2dec791d,0x8773eff9632e8,0x160241f927cf,0x84988c367b906,0x16025d3aa916,0x777ad29c9b7,0x18d88c6074ebf9,0x6582b578cfd03d,0x16026b9b4749,0x18d88e1a428640,0x6582b57a56fe24,0x4ca2dbafde76dc,0x4ca2dbafde999b,0xe85e8cba70d2b,0xe8495597fde8a,0xe849559826b98,0xe8495c9ba9ab0,0xe849769843732,0xe8496fabcdf9e,0x4ca2e8ae2b5ce6,0x4ca2e8ae2f30cd,0x4ca2dbb5a4d3ee,0xe9495803e1471,0xe9495803f5cf8,0x8496a99a9aa01,0xe84955a1f4bf6,0xe8495597fff49,0x8496a984c9b5c,0xe8495598112ea,0x1b6ddee06537b8a,0xe8495598026dd,0xcdc32cd5c5a,0x7572d1513a0,0xe84955980c868,0x296d2d62d92206,0x24b2349ae200,0x84969e49d3b42,0xe84955a8b9f8b,0x2972b268916aca,0x24b2349b04e3,0x7572d3c4d3f,0x7572d14eb08,0xe84955af31df0,0x84969e478a93d,0x296d2d62d93f5f,0x296d2d6321a5c2,0x8496a3679f27e,0x84969e4be5cc7,0x86893d0e34c2d,0x296d4921c28e6e,0x86893cf72e1c0,0x86893d3c53130,0x296d4921c290b1,0x868bc6a232a4d,0xe84b0f4b537e0,0xe85ef4acd7f2f,0x296d48fe0e5bad,0x296e875426a2fc,0xe84bdf2be8e7c,0xe8496fb1d3251,0xe84bdf2bee63f,0xcdc34a2118e,0xe8496fabd0de7,0xe84977f18dde1,0xe85f0ea97196d,0xe85f0ea971bb0,0xe84968d60f00e,0xe84968d60f251,0xcdc70abae88,0x79d03f213ea,0xe84ce309ff3d6,0xce9311b3d5a,0xe84989d867204,0x8496b874260e4,0x84b40e9dc0fa6,0xe84bdf2be8e5d,0xe84958efc5331,0x2972b2689147f7,0xe84958efd9972,0x24b2349ae210,0x296d2d9856bd3f,0x296d6b1ac63c73,0xe849559804afd,0xe8496faf5b072,0x84969e4b19f52,0xe8496fabc5789,0x849a5fb2b9535,0x296d2d6319fdf9,0x296d55fc18fa84,0x8773ee43dc125,0x8773ee4404ec8,0xe8495a44ffd33,0x8496a2dd58895]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_1 : LevelNA s37_T 7 s37_d_7_1 := levelStepA_fast (nl := 150) (nx := s37_x_6) (decHints s37_P 653 [0xc3ad8900d520170c8981f589022c50c,0x81f0028f3adf3d5cd528f2028ff3d017,0xad57370c0ad7bf9009d04ad023ad221f,0x891fba09470c21f470c7421f370c89b1,0x1d670c8b1fba5670c5ed670c738f470c,0xdf60c77450d38ff9c1fc91b91f770c1,0x1f58989870c7aedf60c84f50d41f71e5,0xb74cd76edaedf96cdc911d870c6cd895,0xff3d4ad170c8cd00d1b7170c897cdcad,0x3970c821f7cd209d28ffb8ed2b728f28,0xca4d04b4b70c8cd2d0d222970c8b248f,0x70c22c70c2b4d0f94c70c22e0d222b70,0xadf8d526de70c0050d70c22ad0f98b2d,0x80cd1ff70c03b61f545d0f70c0e70c04,0x51110cd0a08bed9cd280cbed4080c380,0xdbad958f680c9aa7d58f9a1a7da7d62d,0x9a9aa2d399a6ad780c5ad36d13b36d36,0xa6ad0099a9ae1d5e1f9a980c9a5ad009,0xcf922d80c25ad012d80cc9e92b80c9a9,0xc00b9e1f100f80c5e80c226ad0122e80,0x88390c0ced82d2fa7ad47ad2416f9f80,0xca9d07ad890c0f1f300852dfa00b46d3,0x46dded0c90cfa0faa90c0da0a90c0990,0xda7d62d594f00a9d52d3046d60ddaf1f,0xd022f90c728989e90c3eda7dacd9a0a7,0x21a0c0221a0c202f62b0d28f90c222ac,0x4a0c72768f89fa02fa8911b8d12a0c22,0xc0e3d2225a0c2fa28914a0c222eed022,0x22e3d225a0c025a0c2891e251d2225a0,0xc0ca0cbcd08aa0c29a0c0229a0c2fed,0xdccdf1dfa0c0fafa0da0cf1d00ccd0da,0x2f0381fd1fd0fd280b0c60d60d0dcd65,0xd583fd4b0c2cd36d43b36dbad96bacd1,0x912f89206b0c525b0c9a9a3fd0099ae1,0xf3d892fd89896b0c75fd006b0cf3d898,0x8b0c57b0c223fd0427b0cf925fd6b0c,0xad13cd020b0d0b0d02f8b0c0084fd89,0xcb0cc9c7d220d1b94cd16edb0dd6d5fd,0xf22f78f50d50d899220d2cb0c27df042,0x188f82c0c9edb932f78f0591c0c15978,0xd4c0cfada22fa9dfa3488f032fb92c0c,0x2f9ad068f8ad09ad02d8ad44c0c3fa6f,0xcdb4f06c0cfcddb7ecd89206c0c52003,0xc0cc4f22b4f8c0cc4f02ebeedecd72df,0xdb5942f1d6d9]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_2 : List (List Nat) := decSt W_tab 289 [0xe9369078bfb38,0xe9369078d43bf,0x8773ee5b0a180,0x297bd877a66e51,0x296d2d644bf2a2,0x297bd879194b58,0x296d30a6c0ffb9,0x8496b8723cad8,0x84b40e9bd799a,0x296d6639f7cf07,0x24bf32e7c5eb,0x296d2f04157e35,0x296d6639f9178e,0x24bf32e90e72,0x24b2377f5a33,0xe93406e4d4b10,0xf8ad9498ffc11,0xe93406e82d12e,0xed7298abb86b2,0xe93420f89c40d,0x18d88c60605bed,0x84969e75a2e57,0xe84ce30c3a2da,0xce9313eec5e,0xe84c61774fa08,0x849990130e8e8,0xe9379456d60c6,0xe93406fc0c597,0xf8ad949914498,0xe9340ac2d2d75,0xed7298abf5a99,0xe9343b23548f4,0x18d88e030be0d4,0x84d198d5e8255,0x75731698fb5,0x758d1332d57,0xe84db2eef656c,0x8983fd30e840e,0xe84db309e261a,0xcdc70ae3c2b,0xcdc34413690,0x79d03f4a18d,0xaa8b52713af6,0xaa8b53e18a58,0xe84ce30a28179,0xce9311dcafd,0xe849bde89fa67,0x8496ec845e947,0x84b442adf9809,0xe84bdf2bec340,0xe84958efc5574,0x2972b268917cda,0xe84958efd9bb5,0x24b2349b16f3,0x296d2d9856bf82,0x296d6b1ac8ca16,0xe865a7cc80b3e,0x245b07773054b9f,0xcdc32cd807a,0xcdc347a8faf,0x7572d50b14f,0xcdc344136c6,0x296d2d631a003c,0x296d55fc1b8827,0xe849559826c33,0xe8495a4528ad6,0x8496a2dd81638,0xe9369078bfd7b,0xe857f397a2451,0xe9369078fd162,0x8773ee8928683,0xe849559826bf2,0xe8495a5c2da37,0xe8497458c76b9,0x2972bf66de2e15,0x2972bf66e201fc,0x2972b26e57a51d,0x296ef7657dd1c1,0x296d2d62db8fbf,0x296d2daf1bfe04,0x296d2f4ee59a86,0x296d6639f7d14a,0x24bf32e7c82e,0x296d2f06f76338,0x296d2d6744b3e5,0x296d6639fba531,0x24bf32eb9c15,0x24b23a613f36,0xe93406e4fd8b3,0xf8ad9498ffe54,0xf05002bbd7b6b,0x10b10f53f185a42,0xce9328e1a4a,0x160241e4c4ea,0xe849bf850f921,0x8496ee20ce801,0xce963738b03,0xe934072a2aa9a,0xf8ad94993d23b,0xf05002bc14f52,0x10b10f53f1c2e29,0xce936e05211,0x16024636fcb1,0x75db20424f2,0xe9399c29e1762,0xe9399c12c5256,0xce9803b0295,0xed717ae838ff0,0xed7298abbb3d9,0xe93406e4d4b23,0xe93420fbcbd14,0x18d88c609354f4,0xed7298b84e08d,0xf053c43e117cd,0xed72a70ed210f,0x6695cf1b139c2a,0xed7298c2d1c58,0xe93406e4d4b58,0x6582b578cfbe38,0xe93406e4d92c3,0xf05002bbdc3aa,0xce9311a3f40,0xf05002cb742ec,0xe93406e4d4b59,0xe93406e4e0044,0x160241e23753,0xe9340980675a8,0xce9313f1985,0xce95d1070fd,0x16026c6861d8,0xf05002be26e85,0x10b10f53f3d4d5c,0xce95c448aa4,0x16026b9b3544,0xe84c614931553,0xcdc35b18954,0x84998fe4f03f1,0x84998fe4f049f,0xe9379456d8ded,0xed729bd151871,0xe9399c443c049,0xe9399c12d9add,0xce9803c4b1c,0xed717b02938d7,0xed7298af253a0,0xe93406fc0db0a,0xe9343ebc069db,0x18d88e3c9701bb,0xf053c43e26054,0xed72a70ee6996,0x6695cf1b14e4b1,0xed7298d9ffcbf,0xe93406fc02bbf,0x6582b57a429e9f,0xe93407011b6aa,0xf05002c12de71,0xce9316f5a07,0xe93406fc02bc0,0xe9340708d554b,0x1602435517ba,0x75a71009c9b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_2 : LevelNA s37_T 7 s37_d_7_2 := levelStepA_fast (nl := 150) (nx := s37_x_6) (decHints s37_P 713 [0x8952f89281f0022fa89289fa342f50d,0xf3ad7fdb2d0697fd898952f52d869892,0x1d8fd8952f892052f8962ffa89262f98,0xd098ffedfc0c20d2a2098f8fdfc0c06,0x225b8ad223d0c9fd421d6fd0dd52d4b6,0x6d0cfafa3425d0c4ad1dd30d29ad1dd0,0x82d2aad8bad8d0caad46d0c3fa6afafa,0x2d4f21d6a0b60dfa32fa7ad62f002bad,0xccad9d0c20dad0bad0cad028fdaad02,0xe9bd0c7df09d205d0cdad9d0c029595d,0x8f59afd78f50d50de4fbd0cdad7df029,0xc900ccd0c84fe93dd78f2dd1c0c5917,0x88f82c0caedb94dd900c2ddcd0c19190,0xbfdcb2a1ed0c59898988f83dd2c0cbb1,0xe0cbfd1b20d10e0c7df6cde982dfd0c,0xd02dcfd4c0c444c0c0efa6a8e4ffac7d,0xf89efd7896c0c7223dddfd2bfdcfd2df,0xb73b36dbad9efd72d72f82fc4f6c0c72,0x22e0c2f4f0722e0cc972fa8f1e0cf4fc,0x24e0c282f8c0c3e0c22a8f0723e0cf92,0xb8f30d405f50ddb5905f125e0c25b194,0x1d40d8952f89fa7cd115f30d4b8f9b59,0x98f8cdffdead1dd40dffd8952f8915f6,0xcad61d92f52f898952f8900f8989200f,0x3b21ddad98ffc0c68f9b5998f92ffc0c,0xbe0c28bcfd2ae0c288e0c9df0ddfa8df,0xc0433d22ee0c2dfd22f0d2be0c0423d2,0xd42adf221f0c3221f0c00f2201d22ee0,0x4ee0c2e28be0c024be0c92f1e28c8f21,0x4d46d883f0c02223f0c22233d2ee0c02,0xc46d46dbcd825f46da2fa2f46d0346dc,0x8f0c35fb2f7f0ce8f46d9fda2fbdf7f0,0x10f0bf0c80bb2f085d075d00da45fc4d,0x360d0df0c52d52dddf0cf0c243c0cdf0,0xbc2f8d2f55fa9dc2fd2fcedc2f0046d,0x8bc4d1bc2f6bc4dc2f7bc4d25fc2fe2f,0x3a9d52d09f044d55fd2f9bc4dc4df8f,0x65f5dd69001dd301c8995d6900301c00,0x1c20f6fd85f601c88f2f601c601cccd,0xc019ffa0fa801c019f0003f801c06dd7,0x9f0813f29f0fa0faa01c29f0075f0a01,0xdf8adaadc01c30a1d020fc01c849f083,0x1c09adbadf01c3b1d006ddf01c8c5f0e,0xc2dd311c19590211cb5f211c00049f11,0xff2f7f0c00044da9d23f0fdf0c5f0211,0x8653ca2fa2fa9d65f46d0c4d44da9da2,0x53c92dd5f7f0c953cd4fa2f46d59fdcd,0x5f85d6ddb1d75d20fa1d00eb85f3c4d7,0xd60d13f95f052d52d69f611c0f5f000d,0x3c0e8bc4dc4de53cc2fd2fd2fded0046,0x9f711cd2f9bc4d79f8bc4dc4d7bc4d65,0xad301c089301c0c5f052d039fa5f52d8,0x911cdad811c0068f811c0095d0c]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7 : List (List Nat) := (s37_d_7_0 ++ (s37_d_7_1 ++ s37_d_7_2))
theorem s37_l_7 : LevelNA s37_T 7 s37_d_7 := (LevelNA_append s37_l_7_0 (LevelNA_append s37_l_7_1 s37_l_7_2))
def s37_x_7 := toC16 s37_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_7 : 641 = s37_d_7.length := by decide +kernel
def s37_d_8_0 : List (List Nat) := decSt W_tab 289 [0xe852784ef4af4,0xe8495599be4f2,0x1063c9ee91b76d12,0x84969e48cac4f,0x5683da018a23e886,0xe84b0f472f631,0x89ec364fb4e64ddc,0x1063ac9a095d0227,0xe849559866444,0xe84955af6b3a8,0xe8496fac0502a,0x84969e47c3f0a,0x1063e56f58d49d52,0xe84c7b178520a,0x93450146a582c131,0x1063ac9a28fd547d,0xe8495599bedda,0x8496a041c9ca0,0xe857bf9e31528,0x8496a049bf9b2,0xe84b0f48efa02,0x89ec364fb50251ad,0xe8495599be4dd,0xe8495599bea75,0xe8495597fe127,0xe84957a970299,0xe84971a609f1b,0x8496a041c8dfb,0x93450178fd5f1598,0x1063e56f58b89cc4,0x1063e56f58b8ef2d,0xe8495598036ad,0x8823f33d7e4e7,0x5683da33e21c40be,0xe84c7b1783944,0x1063e56f58b8995f,0xe84c7b1783edc,0xe84c7b1798520,0xe8495597fe14c,0x8823f33d7d642,0x93450146a566c0a3,0x93450160a08eea09,0xe849559804d41,0x82740bdb04bd68,0x82740bc290be43,0x93450146a566bd3e,0x82740bc290c3db,0x82740bc2920a1f,0x82740bc4025981,0x1063dc446bb8389f,0xe84bf92882ab4,0xe0618bbbe58a58a4,0x1063c9ee91b77055,0x84969e48caf92,0x5683da018a23ebc9,0x1063ac9a0960b0d7,0xe8495597fe44f,0x1063ac9a0960b0dc,0xe8495597fe0f1,0x1063ac9a0960b0ca,0xe8495598a12e7,0xe8496fac3fecd,0x84969e47fedad,0x1063c9ee91b76db5,0x866be6cd6b878,0x1063c9ee91ee3438,0xe849559b6a827,0x86767554ca2ec,0x1063c9ee91b76cfd,0xe84af54a80db5,0xe84af54a8134d,0xe84af54a95991,0xe8495597fe116,0x866be6cd6a9d3,0x772c807f177,0x84969e48cac3a,0x7572d14dc52,0x84969e48cac2d,0x7572d2bbe2a,0x7572e9c0d8e,0x758ce65aa10,0x4ca2dbc85275ce,0xe849559e1fcc9,0x5683da018a23e871,0x4ca2dbafde76a9,0x4ca2dbafde7c41,0x4ca2dbafdfc285,0x4ca2dbb15011e7,0xe84b0f472f61c,0xcdc4b410ff4,0xe84b0f472f60f,0xcdc4b41158c,0x772c807e2d2,0x89ec364fb4e64dc7,0x7a2c7a849cb33f,0x89ec364fb4e64dba,0x7a2c7a849cb8d7,0xe8495597fe11d,0x1063ac9a095cea72,0xe849559864c8f,0xe8496fac03875,0x84969e47c2755,0xe8495597fed88,0xe8495597fed4a,0xcdc32cd22c7,0xcdc343eb86d,0x7572d14da0d,0x1063ac9a099c96b9,0xe849559801953,0xe8495597fe0f7,0x1063da6f091e8799,0xe84bdf2be8e33,0x2eca7b680c020e73,0x296d2d62d904ac,0x24b2349ae1e6,0xe84955af68d46,0xe8496fac029c8,0x84969e47c18a8,0xe849559863e50,0xe849559c5f8d6,0xe849559863dfa,0xe84bdf2be93d6,0x2972b268914d70,0x24b2349ae789,0xcdc32d4b9a3,0xcdc34450905,0x7572d1b2aa5,0xcdc6526a4bb,0xcdc35b55bc9,0x7572e8b7d69,0x758ce551b0b,0x7572d14cdae,0xe0618be61e929f11,0x1063dc449851d55b,0x990afe3f9485e6a,0x1063dc446bb831e9,0x1063dc446bc263df,0x1063dc446d32b343,0x1063ac9a0960ad9f,0x990afe3f93b9925,0xe84bf92afac90,0x8791446d780bf,0x5683da2bc32c3236,0x1063dc446bb831d7,0xe84bf92882cf4,0xe84bf92897338,0x8791446d76eba,0xe0618bbc1223f560,0xe0618bbbe58a51ee,0xe0618bbbe59483e4,0xe0618bbbe704d348,0xe0618bbd86ce6fca,0x1063accc62caa118,0xe849586197a4d,0xe84c9542def09,0x8499c3de9dde9,0x1063c9ee91b7699f,0x1063c9ee9331eaf9,0x97bfcf8de597d9b,0x95ae08b02d23087,0x84969e48ca8dc,0x84969fe657f12,0x8496b9e2f1b96,0x84b4100c8c938,0x5683da018a23e513,0x5683da018b9e666d,0x5683da032b6802ef,0x89ec364fb4e64a69,0x89ec364fb4f07c5f,0x1063ac9bb4a534f5,0x1064b49fde8e40d2,0x1063ac9a14db985c,0x1063ac9bb4a534e0,0x1063ae71173ee282,0x95ae08af46786a2,0x1063ac9a09591d6c,0xe84955af2ceea,0x1064b49fde8e3a1f,0x297aecf120d1ecb2a,0x1063ac9a09591d54,0xe849559827f71,0xe84955af2ced5,0xe8496fabc6b57,0x84969e4785a37,0x1063da6f091e8afb,0x296d2d62d9080e,0x1063ac9bb4a5208e,0x1063ae71173ece30,0x95ae08af4677250,0x1063da6f0928b63e,0x2eca7b680c0c3d18,0x296d2d62e33351,0xe84956675358b,0xe8497063ed20d,0x84969effac0ed,0xe8498a60871f1,0x8496b8fc460d1,0x84b40f25e0f93,0x84969e47fea56,0xe85e24c809913,0x1ac847878e24af4,0x7572d14dc73,0xcdc32cd1106,0xcdc32cd4808,0xcdc343eddae,0x7572d14ff4e,0xe84c952b5fb43,0x8499c3c71ea23,0x8499c3c6f5c8c,0x8496a22531f92,0x866be6e5de65c,0x9081851e12066,0x1063c9ee91b769e1,0x1063c9eed1050e3c,0x97bfcf91c2ca0de,0x29a0501cfc975b1a1,0xe849559b6aa67,0x1063ac9a4733d0fe,0xe8495597fddd0,0xe849598cd822b,0x8496a22530d8d,0xe84af54a80df3,0x1063c9ee91b7cf26,0x1063cafc2d014d4e,0xe85a2f4c9c13d,0xbfaac57596f0fdfc,0xbfaac55b9bc8cbc5,0x86767554deb70,0x1063c9ee91b9f733,0xe84af54abe3d1,0x866be6cd93413,0xe935a69757aaf,0x1063ac9a09590c9c,0xe84af87043071,0xe85e72bdeb6ee,0xe935a6976c336,0xe84955af2be1a,0x866be6e4986d7,0x84969e47883fc,0x866be6cd6a67c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8_0 : LevelNA s37_T 8 s37_d_8_0 := levelStepA_fast (nl := 641) (nx := s37_x_7) (decHints s37_P 4287 [0x3c2d30ec2d98d39c2d8a11c390909dbd,0xda11c7ac2d8b9d09507ac0dc2d7aa11c,0x8fbd7709c11cebd77731d78c11cdbd2e,0x21c762d56d8d4d98d056d056da8dc11c,0xd39121c88d9d56d62d62d121cb8d56d1,0xd0b321cb8dc2d321cebd66d35d085bc2,0x74ed0943d509d8d321c8bc2df9d66d66,0x821c11df9870db9dc93cdba7ba43dd9d,0xd3d2b30f6ed821c80adbaba09821cf9d,0xbdd7d26d0a21c24d74f030f4cd31d30f,0x39c2d5cda21c2b0ad0bd7d091cda21cf,0xa2d09d21ce9dd21c0cda2d45d08fbc2d,0xde21ca0d2ed008f051add21c1b5eda2d,0x1c81b6ede1de1d09e21cd8de21ca8de1,0x1d398851fc1d41fc1d08c1d393918fe2,0xbc1d1bc1dc1d61f99f99f3939c1d39c,0x500a0d809d99f4adc1d889ed0bc1d99f,0x431c37431c41f19d090e7d3a1f719d09,0xd762d6cd431caed07d88b1f07d07d38f,0x1c7cd7d4dd4d77000b631ca1f8631c2a,0xac1dc1d7c1d1b631c8d1f7733f8cd63,0x931c7c1d5ad79cd50077c0d877a931c3,0xca31c77002b33f38f7a31c61f762d6ad,0xbd66da31c8ced733f77ada31ce1f7a31,0xdc31c339c1d3939c1d7cd4bc1dbbc1de,0xc1d88ded07dc31c35d00e1fc31ca5da5,0x909e4d09bcd0909bcd500a0deed5b4b,0xa7ade31c90d90de31c9cd1a8aea4bb1f,0x12fe31c0fdf31c8ccd09e31cdedeb5a5,0xf97770d70d77c97d9041c9ed77097709,0x743d74fd041c82fd7ccd09041cacd7f9,0x1c81f7ba55705fd141c7c0d7a3930a09,0x7d6fd141c822f7dcd09141c02f784f14,0xd1f241c3adfbdd7d07d8adea31be4d0,0xdf31ceb26d00ced241c24d24d241c5ad,0x1c0cda2dc1d39c1dc1decd241c2b2b2f,0x45d00f1f341c54d54d341c0393baed34,0xe1d05c4f58fcd341c1b2b1b0fd09341c,0x41cfada0d441c6ad0056cd441c09da8d,0x95390390441c81b2b1b12f09441ceed4,0x2d3909c2d7a39398ed3933931d3941f3,0x641cc0d093933c2d31d641c0b18f39c,0xd01dd641cc2d8887fd641cc2d42fc2d5,0xaad741cd4d741c4e0742f2e0741c002a,0x909393909095d4f390741c2dd00bad0,0xc841c8a1a8aea1a1aaad9cd7fd1a0939,0x41c1a1a941ccad39eb5a841c90d1a841,0x78afd4bad78fdc99ede4f7a77a09dad8,0xc9a41ca41c44b4d9c9c9a41cc9c984dd,0xefda41cdfdc95bcad3911df9a41c70d,0x1c05ad9fd0b41c003ad00a39035b0039,0x5b0b41c72f0cfd941c3900b41c24d0b4,0x7a1a4ad50c41cc0d097a30a0a7a77a39,0x7a0bdfd1a391a7ac41c7a1a2dd1ac41c,0xe05006ad1dd0d41c0009d050882fc41c,0x31d0d41c82f006bdad39d41ca0dd41c1,0xc0d7a3933831d56de41c91f0095a8f05,0xc8888b8f56de41c05f556d50556de41c,0xa5d33900039f41c35d05f1e0f41c5e41,0x8f5a0090900950935d0f41c0088df35d,0x1cc8f5fb90d6b1a8aea5a051c8df42db,0x51c11d711d7ffdf95755a5a051cd8f15,0xc8f511d70d11d4b4d9f9251c9dff9f92,0x26d00f000351c030005011df9251c80b,0x51c390026d0351c025f151c526d24d00,0x451c00bd8f545d54d0390045d92f0004,0xac0d5b03031e039300551c394b3045d0,0x1ca1f17d56d033900551c5b008bdf507,0xa0651c0010f08b2f3e0651cd4d1e065,0x751c31de6d243c09eab1fea0931dcdf8,0x8ddf38a8ab2f8afbeb5a751c90dbdf1a,0xcc0d7a39765f340a097309f751cf8f8a,0x851cf2f44ddf34445f44851cc1f50851,0xc9a51cd9b5d20f37349b10f775f7303f,0x3fa51c6dd4455f34411df9a51c70de8f,0xbf8f33e0b51c54db51caed39c2d03901,0x1ca0d00c51c6cd556d95f050b51c03b1,0xd51c762d39f7c51c003b1b09f31e0c5,0x1c0a090039d51c70070a5f7d4dd51c5e,0xe51c008849f0050e51cc0d0300393e5,0x39f51c70007fdf7f51c5b6e0f51c739f,0x1a1a161c09753c39c5d5a9cd0909653c,0x5afdf161c90d161c161c8a49f1a1aa5f,0x7397739d5f161c953c1ac5d59f39eb5a,0xf9f97770d261c261c7b5fc9c9261c7ba,0xdd7d0035b00390f5f261c7c91b59f397,0xe5fc5d391e0361c24d361c000361c5a,0x570461cc0d7a737397e53c090361c69f,0xc7a69f7953c397a461c7ac977a7461c5,0xd561c4e0561c6ade1d05163c5879f461,0x7cdb8d00561c79f000bd5f39561ca0,0xe08a9f008263c000cb000edcbae00ecb,0xa5a62dd4d62d05553d7663c5a00edcb1,0x3c2b06d263c2b06d62daad62d8cd62d5,0x3ed553d53d62d963c5a2b06db9f53d76,0xd06da5f3eda7db2f4e2b06d62d06d62d,0xd53d8a63c5a5a02b2e06d363c8b3ed06,0x27d7d9f007557d63c706d06dc9f3ed53,0xff9a63c27da9f727d72710ff927d7d9d,0x2f9f927d7273c7275caf9173c727d8e9,0x3c0727d2227d27d06f224ef90e27dbad,0x1cdae050027d27d473c226f2f9f92b76,0xbe9f0053d53d1e0c0feb3e00eeb00d1f,0xe0d0ffb4e00ed0fbede9dae0c0feb002,0x35d66d861cd0ffb002b16f002bb9f2,0x861c008573c35da5d300039039861c0,0x73c50053961cc0d0390003961c0a535d,0x73cb61c5f7d42d095a73c55961c00887,0xc5fb90d6b1a8a773cb61c573c5a5a09b,0xf9f7bac61c0770eb5ab61cd73cf7dc73,0x7f9c61c80bc73c5770d7c97873cc61c,0x36ff7d526d24d1e026dd7dd61c03005,0x545d54d2e045da2de61c390026d0d61c,0x93966d7a3966d083c45d0e61c00bd73c,0x8df66d77d66d1a1aded66d35d00ba5d3,0x1a66d8283c77d8a1a183c8a77d263c1a,0xd8a8a0e1a66d877d66d77d39f61c8a1a,0x7d77d2e8a1a1a81a1a573c363c877d77,0x3c66d1af877d77d8a8a1a1a8483c38a7,0xa83c35d983c025da5d347a7a883c3978,0x5dfb06f2a9f25d25d441ec925dacdf9d,0x25d25d442afc9c98856f25d4c9483c42,0x2e4c9c925dc9c99df20e25dc9c983af2,0xc0005af225d25d44c9c92b183c3425d2,0xed001ed1ed2e00e1ed00eedd8d4e0293,0x2d0950391ed1ed1e04b3b2b283c31e01,0xadb9a171c1a42d9a5a099a171c3940f4,0xf9505eb5a171c1a40f393c39fb90d1a1,0x11d70dc94b422c911d2271c11d711d72,0xfc0d7a3930a09bcd2f9271c8b2393c39,0xc0943d66f083c663ccdf66fbcd095066,0x493c8793c09097693c66f593c471c493,0xbac9d9d9aa8993cbaba7763cccdbafb7,0x903d183cc8fba03dbacadba9bf9ba70d,0xd2da2d593c0e1a397ac93c03db93caa0,0xd8fa2d87da2d0fda2d45d0a2d54d3939,0xce93c5a5a056af87dd2db93c0987db9f,0xade1d12fe1de1da0de1d055e2de1d693,0xaea97d6afe2dc93c0997d283c97de1dd,0xc243c09471c0e09eb5a66f90df93c1a8,0xc66f1a3c471c0a3c09793c66f383c963,0xd5a3c5adb90d4a3c1a8a3a3c09dcd2a3,0xd59f2cd36d55f03dd9aaba0a3c6a3c42,0xd7a3caad903d6bfbb63cc9da63c03d03,0x3c803d03dba3c2cd36daa3cba88a3c03,0xf36d2cdba803dba03dba2cdd9aaaa8ca,0xaa03d03d393c2cd03d03d36d80e03d0a,0xc8e1a7af803d03dea3c2cdaaaad9aa09,0x9af8fa2d887da2d87d39d2dd2da2d1a3,0x391a091a87d1e887d87dfbc9f887d87d,0x5a1b3c0e5a8af887d87dd2dd2d5b7a3c,0x9f97de1d97de1deb5e2de2de1d2a3c4e,0x89a9a97d97d1af9a9a97d97dd5f9a9a0,0xc797d97d8af9ae2de2d5b8a3c55a095a,0xfc0d7a3930a09ba43f7ba173cb5d72b3,0x83b3c43d09793c43f783cd63c85f5043,0x55709afc0d6b3c7a739370a095b3c43f,0x9b3c7aaf9af7b3c473a3c31e47779af7,0x7ad9f7a3977a76f7a097a883c273cc97,0xf397abb3cc94a3c507ac0d76f3ab3c0e,0xdf2da0d9b3c7db72b3c7f97f97cb3c76,0x3cf2d983cf9f977f2d7f3d720ff2d73c,0xf2df2da0de4ff3d74ed86ff2d8db3c5a,0xf2da0da83c89f3d5057a0d7f3d775f55,0x1c3cf3dbaf89ca7cb893c1e5f2d85589,0xdbb3c03b3cd7d4caf44d944355f2da0d,0x16de5f216d2fd0adbaf26ddb3c016d24,0xec9397aa6f16d96faad99b26f2e9f16d,0x5ed1c3c45deb3c084d54d01b4b3ca2d0,0xcd984d9b473c216f84d84d26dd84d3fd,0xb3ce1df95b86ff90f905daf84d96f7a3,0xf5f2213f94d4fd6ed94da0dcb3c001b5,0x87c3c7894d8a6f8a3cd994d56f94d94d,0x71cc83cb71cafd7ba79c3c11d77b71c7,0xd943f8dc3cba7cc3cb71c8ac3cba097b,0xc993c43d43fd83c11df943f70d4dd4b4,0xd779af782d3c77fb71d3c43f8fc3c493,0xaf5d3c4aa3c771e49af747dc3c4d3c11,0xc2afbb50d76f4ddba3dd7d3cc976d3c9,0xfc9c9fafba3c7a11df976f70d76f48d3,0x11df9f2d3af11dba11df9f2df970bf76,0xcca3c511d70d11df911dc911df94bd3c,0xdf3df2d77d3c7db7ec3c7f9f9f2d8cd3,0x3c89f2df2d4af89f3d11ded3c0ef2dbf,0xa3ca93c5711df2d11df3df2df2d11dfd,0x4d91e4eaf11df2df2d1e3cf3d0e3c89d,0x22bcd3c216d16dfaf23bac3c2e42e3c4,0x2aaaa34d9416d22216d225f20e16dcfd,0x4d84d23b3bbc3c8ec94e3c216d16d2bf,0xd9c984d1e284d84d35f20e84d2b1bf28,0xc8ef95e3c284d84d2bf2ea3cb93c39c9,0x5af220e94defd294d94d0bf223b3bcc3,0xc24e3c27afc93c5f9d9f994d2294d94d,0xb1e00ee0f0a005b008ad4cd94d94d5e3,0xf390002e3ccaff4df4dae0e0fe0f005,0xf0ff0f000ef0f9ad7ed4e039ce0e0fe,0x6e3c4e0f0ff0f2bf96fd2dd2d39033e,0x300001f01f000e01f00ecd5cd5e054e,0xbe07e3c2e001f01f004e3ca6fe2de2d5,0x8af6af50391e011f11f000e11ffcd1ad,0xfa0df4f0b4f08f5e511f11f005e3cdaf,0x3bfa0d293c003bfa0d89f0095f3bf3b,0xd7e3c06e3c05bcb1b3ce93c553bfa0d,0x37d990b0dd5d9919b0d00060003bfa,0x1c281c00b0d081c181c181c2e030081c,0x81c69581c001014e0790381c562d0018,0x3c39919db600581c681c008e3c0381c5,0x9bae8fae3c4180db0d8e3c14d5db0d9e,0x81c19a92980d1b80d981c491d5d881cd,0x81cead7d0030b0d0ce3c0b7bd5dbe3c8,0xc0bd0be3cc81c1900d81cdad81c0030c,0x91c69091c5e0f81c5e1d0796de3c0d81,0xee3c300cb796091c53f00ce3cf81c190,0x4491c34459391c4fb281c0f3c4fe3c34,0x1f3c591c30008591c002f3c391c1f3c4,0x92f3c791c30891c0791c00b90691c0e9,0x9026795810008d4bf0064d019891c00b,0x1b91c225964db91c45fb91c69681c015,0x13dd91c10108d101b91c885bf64dc91c,0x1c1ab29de91c51d8e3c229d29d91c10f,0x1c53df91c0100100e91c87bf29d5bfd9,0xca0c07bf06bff91c10ca0cf1d1e0f9,0x6f3c0a1c11e08b6f000a1c0c8d0a1c0,0x59149f3c0991944a92126002a1c08f3c,0x3c445959443a1c465f48af3c4b90e903,0xf3c3a1cdf3c594a1c159593a1c3a1ccf,0x95bf448bf59004c264dff3c237dcf3ce,0xa1c4a9295a1c1b80d49159d9ba204c45,0x34ead7d45944abf5a1c9bf4770c1445,0x11cbbf46a1c346bf611c2a0611cda0bd,0xf2f20d0863de9df3c0239a2d9919cbf6,0x8a1c0b9bf9a1c048a1c6f3c21f3c8a1c,0xaa1c6953f0b9ef3c025e1d804c796dbf,0xaa1c80babfba1c04aa1c22f3caa1c03f,0x629fbf699e3c8ebf75f5ebf9f3c39919,0xcf3138fbf80cf18bfebf08dfbf08d1e1,0xdc04cb9b90c6f08f3ce9a04ce907bf0,0xebfc04c891891e04c429a929d04c4498,0xf1f04cfbfa929fbf40dae3c8ebf20fca,0xa0b1c014c34414413c6ffbf8cb204ceb,0xc1cf40b1c3182d23d0c6abe3c20b1ca,0xb1c6ddd0d1b1c114c0e90249d5d2cf3d,0xf2b1cdb9bf1b1c012b1cc7d22b1cf0d1,0xe3c23b1c13fe0d3b1c0b90229a929d3c,0x91e04b1c8dbabf3b1c014b1c4b1c01dc,0x5b1c03000cf0ca1d5b1cd2d5b1c0e90e,0xce2d6b1c0b90b900514c000cf0cbbbbf,0x4c00df0c0bbcbf6b1c03df0cb1d006b1,0xc0bbdbf7b1c2e0887b1c0e8d7b1c0061,0xbb1c69de3c0ab1c95f5ab1c08d7969b1,0xe098bb1c88b1b804cab1c1bb1c4bf0b9,0xc0900db1c50f0db1c031e01e4d0db1c0,0x30001e4d00909fb1c50db1c814c00714,0x2d2e011000c1c0fb1c00914c09850f00,0x1e01100a14c62d5e03e13e01c1c1c1c6,0x8f2c1c58f9a8a8a5e80a0e091c1c1c1c,0xf3092c1c0e9a2c1c9a5e8a58fa14c9a5,0xe1d14c9a2c1c2c1cc14c9a8a8ab14c58,0x224cf25e4914c24cf4cfba714c24d948,0xe0f14c24cf4cfe14c244b14cba314cf2,0xe95c1c1e05c1c5c1ca2d03907dd7dd8,0x24c2e05c1c5c1c00e14ce9c14ca2d38e,0xc1c1e07c1c7c1ce1d000508dd8dd4e00,0x87c1c7c1c1e0f14cb9d14ce1d36e0b97,0xd2229c1c2e14c29c1c2e92e922498c1c,0x9a92a922bc1c229c1c01212d222f0df0,0x1201d01d3e2cc1c2f14c2cc1c22b9222,0xb9ec1c5024c0ec1c08dc1c222cc1c0,0xd1c0562dfc1c000b9ec1c1069693e0b9,0xc00124c100d1c001d1c6900011100790,0x2d1c159f1d3d1c002d1c592d1c2e01d1,0xcf07919191191114d1c0883d1c590590,0x224c593197d1c0190224c14d1c001985,0xbd5d498d1cb5fd9ba1e1000324c00119,0xd1cd5d8424c8d1c19d1cd5da9299d1ca,0x1cc5f679810d19991599930a091624c9,0xd1c37d1b424ccd1c1bd1c37d124c59bd,0x690cda03003dd1cead7d0191010824cb,0xc05e1d796924c0690c00b524cdd1c100,0x9fd1c000b624ced1c100fd1c692e0ed1,0xcf9dd60000e1c690e1c032e00e1c5093,0x99609dd0a0900199019900e1cb24c006,0x4c00c24c9dd6797906b10d1999007910,0xd49b24c61660f1c24c29496cf02e1cd2,0x5e1c1596e1c0bd0005e1c595e1c2e039,0xc4524c22de5fe24c1480d86e1c590059,0x59ae1c5902590034c594f24cae1c29e1,0xc5922dae1c015941d259596a9e1c9e1c,0x1cb9ce1cf5f02b9029a9b9a9b9d6f9e1,0x3dd6fce1c01b901dee1cee1c2624c8ce,0x8234c73d03034e07cf60d7cf0ee1cb9a,0x6f2a35937d30e5d534c00e24c7cf1e08,0x634c990c0034f1c009b22d69f534c19e,0x990c0bd0f24c5f1c1900bd303000990c,0xf1c11e059da0c90cead7d734cc90c000,0xd7cf734cfa03634c00fa00c90c590596,0x73db34c0034c7cf2e088834c0007cf60,0x1c2a2a5903f1cda22d5902ea59724c30,0x22d597f1c100bd592593f1cb34c0bd7f,0x1c008f1ce2d8f1c3e02ae34c08c34c9b,0xb97969f1cc34c0d6f8f1c009f1cb1d9f,0xb9bf1c79fbf1c6904db90b9025b9b979,0x89f9ddcba3dc34cb9cf1c0153fcba3d2,0x1cef1c0924c2bdb92bd0b94bf9dd59dd,0xef1cb92bdd34cb99dd1b969ef]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_d_8_1 : List (List Nat) := decSt W_tab 289 [0x866be6cd6a6f0,0x7572d14dc61,0x84969e48ce6e0,0x7572d2bf8dd,0x97e0edd2de33edc,0x86893cf874499,0x8773ee43dd31e,0x95ae08b02ca8c13,0x8496b9e277731,0x84b4100c124d3,0x849a5fb3ff80e,0x8773ee454b1a1,0x84969fe5ddab0,0x757486d3c0e,0x758e836d890,0x160241e2494c,0x84998fe63636a,0x160243697733,0x75a88007874,0x4ca2dbafde76b8,0x5683da018a242317,0xe85e8cba70ae8,0x5683da1d2515b3f0,0x1065b7272d94fb04,0xe849559e1ff09,0x1063ac9a781e5c05,0xe8495597fddf5,0xe8495c9b80d0d,0xe84976981a98f,0x5683da018a2672a7,0x4ca2dbafe24cc5,0x4ca2dbb1529c27,0x4ca2e8ae2b5aa3,0x4ca2e8ae2ca32a,0x4ca2dbb2c2eeeb,0xe84955a1f2913,0x1b6ddee065358a7,0xcdc32cd10f7,0xe8495597ffe39,0xcdc32cd33b6,0x7572d14eafc,0x29eb1674b417f5cd1,0x1063ac9a099f2030,0xe8495597fddd4,0x1063ac9a099f1fd8,0xe849559c881f5,0x84969e4be5cbb,0xe84b0f472f2c4,0x1063cbec8f015fc7,0x2ec45f6681f2819b,0x296d48fdcacdf5,0x97e0edd2dcedbf7,0xe84b0f4758067,0xe84b118696ce4,0x2eca7b83a6f3d9ff,0x296d48fdcad038,0x86893cf72e1b4,0x86893cf70541d,0xe849559803348,0xcdc32cd68c5,0xcdc343efe6b,0x1065bad1f2669c95,0x1063ac9a09cbbb5d,0xe8495597fde1e,0x1063ac9a09cbbabb,0xe849559f51cd8,0xe8496fb2f08be,0xbfaac58435077c42,0xbfaac55d3d054517,0xbfaac58435077e85,0xa9c7fdaa4c1814,0x1063ac9a0a2a0985,0xe84955a536ba2,0x1063ac9af99a43a6,0xe84955a54b1e3,0x89ec364fb4e64a6f,0x89ec364fb659275e,0x89ec364fb4e8d812,0x7a2c7a84a0895b,0xcdc70aa6601,0xe84955af2d59b,0xe8496fabc721d,0x84969e47860fd,0x1063da6f3e58b4b7,0x2eca7b68413c3b91,0x296d2d981331ca,0xe849559801049,0x1063f246ac28ceec,0x95b24608951730c,0x2eca7b90a540bbc4,0x296d55fc17b1fd,0x1063ac9a52b64bb2,0x1063da6f0a91613d,0x98e9dffa9b6f1ff,0xe849559c0da2c,0x1063da6f091e8439,0xe84bdf2bfd6b7,0x8773ee43dc119,0x1063ac9a54269b13,0x2eca7b680d74e817,0x2eca7b69ad3e8499,0x2ec4403ce1c80580,0x2ec4403c96fa7372,0x296d2d644bde50,0x296d2f04157ad2,0x84969e47845f1,0x296d2d62d9014c,0x24b2349c2a6a,0x24b2360c79cc,0x1063ecc4e31f4c80,0xe93406e4d4a84,0x1063ae710e9e3b8e,0x95ae08aebc6dfae,0x1063ac9bac1b7b1b,0xe8495833b691f,0x1063ecc4e4922987,0xe93406fc0278b,0x18fa26952046559ce,0xe84989d67dbec,0x8496b8723cacc,0x84b40e9bd798e,0x7572d1757ee,0xe84db2eeb9185,0xcdc70aa6844,0xaa8b526d670f,0xe84955dd4ba9e,0xe8496fd9e5720,0x84969e75a4600,0x1063da6f3e58b6fa,0x2eca7b68413c3dd4,0x296d2d9813340d,0xcdc32cd45c6,0xe84d3116fa649,0x849a5fb2b9529,0x2eca7b90a540be07,0x296d55fc17b440,0x1063da6f095f8329,0xe849559c0dc6f,0x1063da6f092111dc,0xe84bdf2c2645a,0x8773ee4404ebc,0xe849559c222b0,0x2eca7b680c0498b6,0x2972b268951df4,0x2972b26a056d56,0x296d2d631b467d,0x296d2d62db8eef,0x24b2349eb80d,0x24b2360f076f,0xe84ce309ead7d,0xce93119f701,0xe8496fd9e3f6b,0x84969e75a2e4b,0xe84955deb9018,0xe84ce30a28164,0xce9311dcae8,0x162005d4b51bdcb,0xcdc38936e09,0x75731698fa9,0x758d1332d4b,0xe8497230277fe,0x8496a0cbe66de,0xe93406e4d77ab,0xed7298abb846f,0xf05002bbd7928,0x10b10f53f1857ff,0xce9328b8ca7,0x160241e23747,0x84969e4784954,0xe84ce30c3a097,0xce9313eea1b,0xe84c6fac2209e,0x84999e5ee5ed9,0xe84c614931505,0x84998fe4f03e5,0xce9637388c0,0xe93406ff32092,0xed7298abcccf6,0xf05002bbec1af,0x10b10f53f19a086,0xce933fe6d0e,0x1602435517ae,0x75a71009c8f,0x7572e87aab2,0x758ce514854]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8_1 : LevelNA s37_T 8 s37_d_8_1 := levelStepA_fast (nl := 641) (nx := s37_x_7) (decHints s37_P 4132 [0x53f002c0324c2bd0b99dd59dd163c76d,0xf34c62d00002cb92bde34cb99dd1b969,0x44c62d4e094f94f8e094f94f62d2e0,0x6793bd03bd3bd562d94f94f1e08144c0,0x44c0344c3bd083f83f3e083f69010001,0x83f83f2e06000e3bd4e03bd3bd83f004,0x1681cb0d883f83f3e08544c3bd3bdbe0,0x2121744cb0d24a51d1444c22144ca9f0,0x502c2e2292402c2244c2402c06f2402c,0xd602c562dd9f502c1e2402c0251d51d2,0x602c681c69702c0844c681c211267904,0x92aa44c1213d64d1702c018d944c104d,0x953d59b44c592c6d6bf0e3d27bfe9f05,0x159e3d592e3d59c6de3d59944c02a2a5,0xd20de9c8de9218d0e9e3dc44c41dc6d,0x128de928d28f3c28d16fe9828de90e92,0xb02c2d44c2b02c2112128dc44c12d9cf,0xc02c1e2b02c1251d51d2218d222a9292,0x744ca92904d602c13d602c273c1104d1,0x18d18df44c04d602c1702c51d702c25b,0x2a89054ce3d2e22913d13d225bf1702c,0x3d22c6d02e3de3d2e2e3d226f2c6d259,0xd41dc6d59acfe3d2e2c6dc6d2154c2e,0x41d2220ee3dc6d241d2e3d59f44c22a0,0x2e9e3de3df6f241d2c6dc6d05912e3d2,0x228de92e920d4a12d9cfe9218d2e218d,0xb12228d28d12d2220e28d2473c9cf12d,0xe065d65d0028d28df6f212d29cf9cf07,0x65d65d00f1d691e08454c9e00e65d2,0x59c00c654cfa0c2e04bdf1d1e04ba44c,0x4c5e0fa0c059590c00c159f1d2e0fa0c,0x65d1e08754c3e00e65d0065d65d2e065,0xc002e31f04fe0f1df1d005bb44c0065d,0xe02ce02c5bc44c0031f31f1e0e02ce02,0x8954cf02c49d193931e01fd09f02c5,0x9990996007930112c0a090001fd0f02c,0x9f0212cc54c00b54c112c679212c10d1,0x49412c873cd9ba1e101b54c07f49bcff,0x2c88d54c412c6a9512ca929512c1b80d,0x73c679612c10d199962a7930a096a951,0x64c2ad54c712c664d612c64d59612c9,0x912cda1e03812cead7d60601064d612c,0x12c039a2d99190912c02ae54c812c603,0xbd0b12c08f54ca12c61e0b12c63d1e0a,0x90594264ce12c4e54cd12c36f14164c5,0x1dd12cccfe12c01596a592598d12c025,0xc122ce9022c022c46f02e9049f12c594,0xfdcf0e912d122cccf022c01e9f0d2f54,0x164cdcf52d464c003086d691e060ddc,0x52d564c1e060ddcfdcf030fa052d0690,0xd2d422c422c3e052d086d0264cdcf0,0xcc1d0e0968f0522cccf422c00522ca1d,0x664c622c49d49d622c1939339f34c622,0x2c5964c622cc1d07d8764c0907d1fd00,0x4c091fd49d193933901fda64c0090972,0x22c1a1a8a8a5e80a0e091fd0722c00b6,0x309822c8b1e1a4e8a954c044c9a822c8,0x64c09e64c9a822c822c1a1a8a8a8c64c,0x9764cba174c1fd074c0b7d49d193934f,0x64c4bcf244c2144cb7db7dc94b44b7dd,0x4c2b7db7dc94b44374cba274cb7d4b4c,0x21e4b4e4b64c2b7db7dbac94b4d94847,0xc000674c2b7db7dc94b44d64cba34b7d,0x4f1e0a4fa4fe1d00050964ce1d4e0774,0x3000a4fa4f1e02b2be64ce1d35e0a4fa,0x22c10d1999991874c340a09544c4b0d3,0xd44a22c34644c2344c37d44922c46799,0x93b0d34444c449a74cb0d3974c922c37,0x9c22cabd5d1494941b22c4d9bab74c01,0x1d0d74c796c74cc22cd5d44b22c34a92,0x1b974cd22c31e0e22c693e0d22c05e,0xa3f0eb0da3f4b0da3fb0d9934b0de22c,0xd883cf74c1b0de74ca3f4b3d4032c344,0xab0d074c983c891f74cb0d1744c149b0,0xb3f5174c89b3fa83c89b3f40d21b74c4,0x96989332c93f89894a4a201a74c4ab0d,0xe74c084c00332c894a894ab3f693f896,0xfb0d49b0d01d2c74c22274c56f0b953f,0xca3f48032c1e4a3fa3f4b0d4b0db0da3,0xd432c80d2af50d432c284c80d1b0d184,0x950d432c1980d80d180d150d50d80d50,0x584ca92940deb474c3af384c532c80d4,0x3fca574c89b3f4af89b3f891284cb0d4,0x9784c8940d40d89332c684c89894a4ab,0xb184c29a92084c332c894a89b3f93fa,0x732c1e2632c2674c2632c5af2632c2b9,0x3c0832c060732c222632c049201d01d2,0x690932c2e0d74c00832c5774c0832c29,0x9884c034509932c000084c832c93f069,0x959d59d6cf24459dd930dba66a9059d6,0x59da84c24430d9bf959d984c430d41ef,0x4e4f9f959d59dba30d24d94a9f9f959d,0xf9f959d59db84c24430dba641ef959d2,0x32cb32c1e0b2db2da2d0390b2da2d7e0,0x62e0b32cb32c000b984cb2da2d68e0b,0xd465b79c32c10d1999791640a0964d66,0x16664dc32cc84c4430d64464d64d2430,0x32c1b80d4929130d4d9ba66a9036429d,0xd09919a9d32cd84c4430d644a91129dd,0x2c08c84cb2d66e0e32c63d00b2d039a2,0xf0d2d84c2984c0e920d32d64b884c0e3,0x84c2042c042c22e9c7d49232d43ba84c,0xa9216622142c2042c0292f0d2f0d1e2b,0x9112242c3a2914230d2d9266a9691926,0x9194c12126094c1a9242c22a930d6224,0x2230d6a9224929342c3a294930d2d92a,0x21a912b80d59222a02a261619a9342c2,0xc2442c04982d222aa2442c82d282d242,0x9196e12e14d191950d6b3c14d1122542,0x14dc3dc3d1e1950d742c0b50dc3dc3d1,0x94394c742cc3dc3d1919294c50d1114d,0x294c0bd59034ea59594c0dd4494c4445,0x94c0dd694c4842c315982a2a5900ddda,0xd20de90add63d0239e9b3d99e999197,0xd694ce9a42c01addadde92e9add7b3c2,0x69394c53fb90025b9b979b9796894cad,0x4cb9c42c01bddbdde74c2b9bddaafbdd,0x694ac94c2b94c32d349498994cbdd879,0x1289118917f5d94c8917f8917f6296db,0x9117f62989696989894a4a89e94c8921,0x4c706bd7994c03743d090e42cf94c898,0xa4c47d44c2776bd72746bdfb7ba0bb9,0x4c0f0d2d5d20bf94ce982a4c6bd1a4c4,0x27f6496294904d01da3d29d22a4cb94a,0x4cf74c04d114a114ac04c27f527f9b3c,0x37f4a4a6a4c127f62937f694a37f895a,0x44c252cd04c1495a4cb3da94c4917a4c,0xc0a092b9b98a4c04df44c2596a4c591e,0xc3f10d111999844c199f3c399352cab3,0x4cc3f199a4c0b3d352cc3fc3f1919679,0x2d847f39a4c50dbb3cba4c1934971daa,0xbdda944c2059247fead7dca4c0bd32,0xcb3c7967a4cda4c47f022d22d752c12a,0xc153f69952c0aa4c53f20b92852c5e1d,0x4c1296c94c291952c0a3dda4c04d852,0xc129e94c2912e912de925941d591ecfe,0x9014cdb3c8959ea4c189ca8bf1ecff04,0xa4c5900d590b4c598900dfa4c5961d25,0x41d41d595961d59fed00d5900d61d596,0x4ce9b2de9e94a4ae92b4c61d1b4c00d1,0xe9e972de9114c72deb3ce9ead72de9f9,0xb97929793b4c72d1b4cead172d18d12d,0xcb9c6f30d86fb930dd6d697a4c00b95,0x89558989d6d82b4c30d1d6db9d6db99c,0xb89baf8900d62a5b4c61d89694b4c4a1,0x900d2a2a8961d61d8989fed2a0590cfb,0xc61d897b4c89598900dbb89061d6b4c8,0xa5961d59fed2a2a2e00d5900d2a2a8b4,0xb4cfed00d5900d00d62e2b61d61d2a02,0x9b2d20d20d1e4ae90e4af5d2b61d61d9,0xde972de9a04c20d20d1eb2d1c3cb2de,0xd1b6b4c4ae9b2db2d62e20d0ebb20d02,0x1280d4caf4b4c1910494c96d20d72d72,0xc52dea4c08dbba4c03594c4fa60d21d2,0xc2a44c8cb4ce24c21e421d421d21d5b4,0x2d0d37d0fb4c3aeb4c421d6a3a4fb054,0xc4c023d221cf96f6b4c0694ceb4ce9,0xc59433d22cfa6f0794cfb4cb92e0d64d,0xc59342c4c8d0c41c4c4593154c4fa4,0xc315941d259596a5922d2598d0c59d,0x4c7b4c0bd002b1c4c34c4c8d0c3c4c4d,0xcca4c060d21d1b2c4cfa1e43432592f2,0xc88c4c034c20e21d8b4c52d0b4c086c4,0x59222a02abc4c6aac4c21d4ebacf2b44,0xda1dd2da4d5b3c4c2a4dbbf0222d022d,0x6f2c44c0e23da4da4d9b4c68f1b4c023,0x4c2b4c41d041d02acc4c23da4d494ebf,0xdb1dda4c0e2db4d5b4c4c2b4dcbf02dc,0xdcc4cb4d29433d33dd6f233db4db4d33,0x8d2a3d0a3d2ec4c3b4c12d012d020d33,0xd23cf38ddaf38d38d7bd63f0894ce8d3,0xdb95ea92979297bdcc4c38d29490e7b,0xc0c3e30deaf30dd6db98a4cb94a4cb93,0xc0cbb0c4c30d30d79291292ed6d084c9,0xd14dd9ba80db3d2d3c2e1d6dd6dec4c9,0xd1b80db3d80db3dc3dc3d49b3d80db3,0x14d8e10d4cc3d80db3dfc4c14d1a9298,0xdc3dc3d80d1d4c2e14d80d14d50d3d3c,0xd11c3dc3d80d742c80d0b50d742c0b50,0xd4c742cc3dc3d3d4c80d2d4c50d14d14,0x62c89f52ca9a92e30d894d3c30d8e14,0xd4c8930d30d611ea98f52ca9a989062c,0x7d4c4594594a9a9062c062c6d4cf52c5,0xcfb5920dd591bfc4c592aa598d4c0dd4,0xe949e9ad4c0dd9d4c842c4410dd595d4,0x3ce92e96d4cc7de92adde9d0de9b3d49,0x929a9bd4cadd9d4ca42ce97b10eadd5d,0xd6d3c2b9bddb92b0d4cb92e0db9b929b,0xd4cbdd8ad4cc42cb9bb1bddbdd184cbd,0x2c1e1429a92940d4a8ed4c32d449498c,0x894a4a891e4c8917fca0e4c8917f89e4,0x4ce42c2e4c898917f1a9298940d40d89,0xe4c24d940bed4c76bd7cd4c74743d74a,0xcba376bd2226bd24e44e4c26bd6bdba3,0x2e9498e4c227e4c26bd6bd6e4c2445e4,0x1222f0df0d22162c26e4c2162c22e4c,0x2c27e4c2362c22b929a922262c22162c,0x49462c222362c01201d01d22a3d22236,0x4c284c27fca27f7d3c37f1e1a949a929,0xf4a4aae4c27f1a92937f40d4a37f899e,0xcd9ba9e4cb3ddd4c49180d80d18a4c37,0x3fb3d50da929c3f3a111d4c49352c8d3,0xd44971dde4cc3fb3d8be4c352c19c3fc,0x598fe4c422d847f4ce4c50dfafee4c80,0xd752c22d182d247f6a47faa752cae4c2,0xe0d852c0bf2b929a904d1f4c47f22d22,0x852c04d1952c01d952c2de4c384c852c,0xdbd3cd9baa9fd4c291952ca3da3d1f4c,0x9d3fd3f484c11a929d3f1b80d4930d30,0xca94a9295f4ccaa9d3f882f4c30d6a9a,0x2d482d41d6f4c00d43f4c8941d61dcd3,0xd41d82d282d41daa00d82d41d00d2598,0x490e4a41d41d61d7f4c00d2a182d6a82,0x4cc7d12d72dd0deadc7d12d72d1bf2e9,0x12d72d7f4cead20d1c7df0dc7d12d24f,0xd8f4c4a30d30dfd3cca30d1e4c29112d,0xd3f889f4c30d6a9a9d3fd3f684cd3f40,0xf4c61d8940dcf4c4acaca8989204c1a9,0xd61d8989fedbb890e3c89bb8959a989d,0xff4c590c4c61def4c00d2a89af4c8961,0xd5982d89105c61d89005c8900dbb89,0xd82dfed61d61d82d3e00d61d59ae4c59,0xd61d61d205cfed00d00d2a5918982d61,0xcead72de92e4ce9eade96e4ae9dc4c82,0x7dabc7dbf4c0eabc7dead0e72dead1e3,0x4cc7d72d72d2bef4ceadead20d7b14ac,0x2494248fd922e3c448fcf4c80d127bec,0x4c421d21d2adf492448f3a92980d3a44,0x1d21e21d24446b5f4c28305cee4c248d,0x4421d21d34605c222505c2446a3a1e42,0x2d0dd0d229bf222492805c23a6a705c2,0xd223d22bf2a4def4c29d4c22705c23d2,0xe0d22abf1e229a9223da4d0422223d23,0x2233d24e3c2b4d2ad4c805c33d1e2e0d,0xc2aa662cff4c1e433d2b4d04233d33d2,0x762c905c662c444662c82d2762c6afe4,0xadf248faa2fbfe4c22b05cadf3e4a05c,0xf4c221d21d44b05c5e42adf2248f3422,0xc222e05c221d21e21d29b6f4c28c05c0,0x2d1e4115c26a6a015c221d21d3444f05,0x1e2962c2862c3482d222aa2862c82d28,0x15c23d2a4da4d2905c1e222d222d222d,0x2a4d20e23d9b7f4c223d23da4da4d220,0xd22215c223d23da4da4d022d4924223d,0xd222b4db4d2a05c2241d22241d41d241,0xe33db4d233d33d1f4c2b4db4d115c33,0x2233d33d215c2b4db4d041d2924233d2,0xd2a3d222a3d2a3d212d22212d12d212d,0xbd80e38d25e3c38d7bd7bd2bd4c38d38,0x9197bd7bd215c238d38d012d29249227,0x7f33e0e963d0e900e98b039a2d09919e,0xe0b90b99b05e1d798b98b90edf0e9e9b,0xd48d60d48d111c00b9b9c7f3000b9692,0x57f52d088315c03357fda48d48d57f60,0xb4c815c48d857f57f454c8615cc4d57f,0x15cfa60dfcf8d62ca15cc62c915c48dc,0xc0c15c8bdb15c8bd92d92dd62c554c86,0x2df15c92ddb4cfcf52d00e15c8cf0d15,0x8cf884bc15c234c060d0ee3f08025c9,0xd00505ce3f3e0272c525c044d0172c00,0xdf69052d725c0060d0ef3f00625c44,0xd75d8e052d06900605cf3f1e0572c52d,0x75d32e0a1d2e04b915c2e00e75d00075,0x85d4e0825c2e063da1d00705ceb4c75d,0x3000b1d691e05ba15c2e00e85d2e085d,0x550002a2a669b1d1e0805cfb4c85d85d,0x514c95d06e3c0f8d825c95d06900b90,0x1c672c672c95d00c4cf8d2a095d95d1e,0x772c00494c1c4c672c772c0772c5e04f,0x92d8925cfa05dd01e5dd0fa5ddfa5dd0,0xac25c092dda92d734cfab25c0fa654c0,0x594cfa2c4cfa5dd5dde25c000d25c0f,0x59872c0b25c19f2e0035c092d92df25c,0x29f3e019f59059872c11e05919f0019f,0x59059972c15929f2e029f59972cc25c,0x1d0b7fd2db7ff25cedf2e08135c0029f,0x2a435c0335c0edf694c3c4c8b031e08a,0xc9b038b1d1e0c7fe2dc7f035c111c3e0,0x634c1e00e23f1e023f1b111c0794c4c4,0xd1e0b05c5c4c23f23fce08535c734c00,0x48d9b8925c57fdac62cda348d0044d44,0x35cc4d52d088735c048d48d60d48d60d,0xe35cc62cd35c8c4cc35c48d48d754c8a,0x35c854c8a35c60dfcffcf635c92dd62c,0x5c9c4cfcf92d52d00145ca34c0045c0f,0x35c834c60d0ee3f00d25c08345c92d24,0x25c00845c44d0e05ce3f5e0a34c884bf,0xdf0f05cf3f2e052d945c060d0ef3f0e,0x33e03bd35c002e75d00f25cde052d0,0x5c7e0a45c4e0a1da1d015cac4c75d75d,0x30004be35c000e85d0085d85d00003,0xfe0b45c4e0b1db1d00115cbc4c85d85d,0x215ccc4c71f71f3e0a72ca72c2e71f01,0x335c0f8df8d00e2a00e2a0a72ca72c,0xd95dd34c00e95df8d0f8df8da45c95d0,0xb45c0dc4c2b4cf8df8d7902a2a95d095,0x2bd02bd20d20d00e20d020d95d95d,0xd01e1df0614c0eb2d07e3c0eb2d02bd,0x1df1dfb45c0ec4c3b4cb2db2d79020d2]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_d_8 : List (List Nat) := (s37_d_8_0 ++ s37_d_8_1)
theorem s37_l_8 : LevelNA s37_T 8 s37_d_8 := (LevelNA_append s37_l_8_0 s37_l_8_1)
def s37_x_8 := toC16 s37_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_8 : 425 = s37_d_8.length := by decide +kernel
def s37_d_9_0 : List (List Nat) := decSt W_tab 289 [0xe8495597fe101,0xe8495599be4d2,0xe84c7b1783939,0x82740bc290be38,0xe8495597fe444,0xe84af54a80daa,0x7572d14dc47,0x4ca2dbafde769e,0xcdc4b410fe9,0x7a2c7a849cb334,0xe8495597fe0ec,0xcdc32cd10c4,0xe8495597fe0df,0xcdc32cd165c,0xcdc32ce5ca0,0xcdc343eac02,0x7572d14cda2,0x1063dc446bb8389c,0xe84bf92882ab1,0xe0618bbbe58a58a1,0xe849586198100,0x1063c9ee91b77052,0x84969e48caf8f,0x5683da018a23ebc6,0x89ec364fb4e6511c,0x1063ac9a0960ad79,0xe8495597fdd8e,0x1063ac9a0960ad67,0xe8495598a0f84,0xe84955afa5ee8,0xe8496fac3fb6a,0x84969e47fea4a,0xcdc32cd10e5,0x8499c3c6f6e85,0xe8495861833fa,0xe84c952b36da0,0x8499c3c6f5c80,0x866be6cd6b875,0x1063c9ee91ee3435,0xe849559b6a824,0xbfaac57596f0fbb9,0x86767554ca2e9,0xe84af54a80fea,0x1063c9ee91b76990,0xe84af54a9562e,0xe8495597fddb3,0x866be6cd6a670,0x86893cf706616,0x84969e48ca8ca,0x7572d2bbac7,0x84969e48ca8cd,0x7572e9c0a2b,0x758ce65a6ad,0x5683da1d2515b1ad,0xe849559e1fcc6,0x4ca2dbafde78de,0x5683da018a23e504,0x4ca2dbafdfbf22,0x4ca2dbb1500e84,0xcdc32cd10d3,0xe849559801b92,0x1063cbc3f451172e,0xe84b0f471ac6b,0x86893cf705411,0xcdc32cd1102,0xe849559804315,0xbfaac55b9bc8cb8e,0xa9c7fda8d7f4cb,0xa9c7fdaa498a71,0xe84955980969f,0xe84955a54afa0,0x89ec364fb4e64a57,0x7a2c7a849cb574,0x7a2c7a849dfbb8,0xe8495597fdd94,0x1063acd62009caa3,0x1063da6f091e8436,0xe84bdf2be8e30,0x2eca7b680c020b10]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_9_0 : LevelNA s37_T 9 s37_d_9_0 := levelStepA_fast (nl := 425) (nx := s37_x_8) (decHints s37_P 4155 [0x998d090950e0958d09c0d09dbd093909,0x4f56d58d58db9dc2d5b31d090958d1e0,0xfbdc2d58d58d4b56d0e58debd8bc2d87,0x58d58dd9dc2db8d30f80cd1e0958d58d,0xd8dfb34d34d098e9d0998d09091cd56d,0x1d3e4d0ae4d70ad33f34d0b7c1de4d88,0x7d06ed33f34d8c0dc0d34d34d5ed739c,0xdc1d34d34d07d33f0e34d4cd4bc1d574,0x1fc1d18f07d08f71ad75cdfb34d34d7e,0x6df6d093909398e9d0951f33f34d34d4,0xf6df6d5ed7a861f81d81d39088ed09f,0xf6df6d381d300a81d81d081d39881f,0x55b00f6df6dc0df6d081d39f6d81d390,0xf6df6d38f7a81d39a1f0884ad09f6d0,0x4f00c1f50952df2df098ed09d8d09b1f,0xd502dfa0d6cd0055aed5547d52dfa0d8,0x7cd0955c0d2e5395552dfa0d350a5547,0x31d0a31d0931d1e52dfa0d9cd0bed088,0x7dc0de7d85ad390c1f00ee7d2ad084ed,0x5e38ced0e7de7d7ad03335e1f00e7de,0xfd0e7de7ddcd03388888dede7d000e7d,0x909b84f00e69d5ed70912f81d397b9d0,0x9d3083fd81d081d3972fd0769d3981d3,0x5fd069d7c0d69d0390b81d3900069d6,0x9d9ad781d398ad06fd7822f69d05747d,0x47d000ed4d81f0cb74f47d0ecd069d6,0xd4dd4dfcd00d4dd4d2fd00ced47d00,0x2edd4dd4d8fd062f0842f47d08b4fd4d,0xa0d700f1f5509555182c182ca0d3ad07,0x2ca0d351dd5550182ca0d9fd00547d57,0xdcad0d4f02dd78aad55c0d2e53955518,0x1d396cd00ea5d81d39dbebd1e5182ca0,0x2e3039a5d81d395bfcd0a5da5d3381d8,0xdbfbd4dd0a5da5d3381d39888dada5d0,0x82ca0d039005509555282c282ca0d039,0xe5393903935055500a0d003955055052,0x72f091e5282ca0d03900888bfd55c0d1,0xcd0e0950900e09c0d0e093980a0a1e09,0xd22f1a8a9b7cd0e0990d0e094ad0e095,0x90d90d8a80e90ddad8a1a6bb4f890d90,0xf890d90da8f1aeaea882f90d90dbfd7b,0xa8aacd09890d0990d091a0aeaea09805,0xd8a80e90de4f8a1a6bc4f890d90d32f1,0xf1aeaea815f0a0990d90dcfd7b90d90,0x78d8f39734c8f788df09792f890d90d0,0xd09dc91ad780cde8f5835f0770d70d8,0x970d770d70d6fd7c94b478cb8cdf90e7,0x70d4f9470d70dafd4c92dd77fdf942ff,0xd70d45fc9b2f43b82f70d70ddfdc970d,0x1fc98f8ff970d70d55f4b488810ff970,0xd70d4f9470d70d3dd4c9d1ff90e70d9,0x70df2fc965f43bf4f8d970d70defdc97,0x4da1f0ebb8d2e375f1e33b3303ff970d,0x4d00024d05b62f024d24d8ad0bed00e2,0x3981d20f024d24d85f07bb2feaea3b32,0xcd00e54debd9d3903981d3981d03981d,0xa3954d1e054d54d5b8fd054d54d0bb9,0x5013f5056dd054d54d85f07b9b3ba8f,0xfadfadecd000fd0efadb1f0eb1cd0505,0x20f07b9b3b05f0a5fad00fadfad4dd00,0x1d0857d31d57d5ad57d57dfadfad6dd0,0x68d68d391d91da5f1391d0895f068d89,0x57d653c68dfdf91d8849f57d08d068d8,0x9753c0857d00e57d0a19090e1906ad0e,0x91991d19859f068d68d99193191991d1,0x19790e1910d3e1900068d68d991991d1,0x9f068d68d1e19f5f08d5f57d57d68d06,0x1d882c6995f031d782c782ce1f5782c6,0x5d08d03d1dd1d882c13d1d0e53cd1d0d,0x1119d19d08dd1d882c88879f782c08d0,0x4e1e53c00e67f5b39f019d01e19d0333,0x6f033118363c19d19d67f00067f05e3,0x91da82c1a82c7ad39a82c663c067f67f,0xc391d91d110111c82c0b82ce5d199999,0x91db9f1763ca82c1d1d01105db82cb82,0xd00ced9bd19bdd1d050e9bd963cb82c1,0x70f70f6970f5ba5f00d1dd1d7901e9b,0xf0070f70f00170f100011d1d000d1d0,0x70fd9f0d63c0c9f1d1d08a63c9bd9bd7,0x1679092c69953c01f82cf82cf1f5870f,0x92c816f1e9ff82c105d103d1d092c01e,0x79292c69199931d0192c039192c1d1d0,0x8273c192c08d00030013e06608d0006,0xcb05d573c011473c33431d83d00292c0,0xf64d74d74d49f37d83d02f83d83d08d0,0x983d973c74d88f9f83d74da63c42b79,0xd10d74d19c73c9937d18a73c3440a83d,0x9f45e83d4eed0e83d6d73c7964d74d74,0xd74d437d2bb63c64d74d74d763c37d4a,0x3d383d74d74d273c37d74d74d464d474,0x83c64d74d74d183c37d083c4836f83d8,0x5d483c08d1193d1383c1311133131d12,0x5d111a92993d3ad5f4993dbcd1b5dd9b,0x83c93d85b36fb5d93d1c9f29d1193d1d,0xeb5d8983c193d1883c13411344b5d17,0xf49d5db5db5d0e93db5db5d4ccdb5dd9,0x93d4d5da989f2929d93d93d3a93d6bb5,0xdb5d3193d93d26fd5d93d93d429d493d,0x3d83c29d93d93dc83cd5d56f47bf9fb5,0x6d01ee6d0e6de6dea0ee6d4e3133312e,0xdb9f02a163c008bd8bdda8bd6bc5f00e,0x3ce6de6d338bd0008bd01bd63c08bd8b,0x1991d091d3af08bd8bd2af04b3b7b77,0x9d0dcd0e79d390e79d00091d00091d99,0xd006f020d263c00cddcdd63d879d00e7,0xc79d79d30cdd1e0cddcdd1bd9f0cddcd,0x6d1d0d1d4af0cddcdd2af04b3b7b873,0xd000fd0e89d50e89d0d1d2e05afd1d79,0x3c00663c0dddddd69ddd5b653c001e89,0x73c89d89d30ddd00dddddd00dddddd96,0x3c4b33b3109dddddd4af03af04b3b7b9,0xe31493c0150f1033393c0950f50f0929,0x50f793c033693c1593c0950f00050f05,0xe3df0051493c13df10001100893c050f,0xdf3df00114bd691e1014e01e10113e00,0x3c1edd1444de1b92cb92c00110011003,0xf1129291e13a3a1e14916e44eedd1169,0x8c1c1144eddedd314df4df28c1c4df4d,0x7dd7dd1e0990195e0a93c24df4df993c,0x2ce92c006f0000e7dd390793c07dd1e0,0x93ce97dd7dd32e096d2e063d63d8e0e9,0xd1e07906061e0b93c2e0e92ce92c1e09,0x663c00e8dd0050893c08dd1e08dd8d,0xa93cb98dd8dd32e06969ae0f92cf92c0,0x77f199d002fd77f1176d0f92cf92c3e0,0xc11c93c1099d01101e176d2e00e77f51,0xf01176d077f77f11691899d002a2c2a2,0x99167d167d3fd3982a2c2a2c1199d06a,0x111991dc82c078de5d19999991d11911,0x78d1198f93c167d1e93c01178d1978d1,0xe67d19004fd67d0a67d0967d167d1a3c,0x9901c93c0178d101191d991391d67d00,0x78d1919062a3c79078d78d10d78d1919,0xa3c0883a3c167d67d78d0190191e078d,0x5a2c5a2c55a2c07a3c078d78d91d196,0x919990996a2c00030019a3c000398a3c,0xc0e5d0e5d661ba3c0aa3c6797906a2c6,0x191905fd73f11006a2cda3c00ca3c5a2,0x1999d192e1191e10e73f1173f176d0,0xf73f115cf176d02e1905cf5cf11e93c1,0xe1992e15cf5cf1176d01919ea3c01173,0x492e1bd111bd149491bd6fd1bd2e1991,0x94960f4949ca3c7a2c0e60f113a3c10e,0x87af1bd1bd99160f60f1129291e13a14,0x9099103939001b3c7a2c60f60f114949,0xac5d08ad0c5d002b3c73d00110303191,0x73d73d03034b0a3c0088d3e0b9f73de,0xc5d0073d3b3c07afc5d1e073dda73d00,0x5d006b3c73d05b3c59304b3c00590c5d,0x73d088d0c5d00e73dea0ec5d88d0c5dc,0x3c073d73dda73d0073d88d0596af073d,0x88d08af59c5dc5d99073d02a59f5d0ea,0x11311199110a1091aaf073d73d7b3c59,0x1919e6f9ade6f11661179139d110d119,0xa2c0e39d1949193e1191e1e6fcb0e39d,0x2b3b3c11e6fe6f99139d39d2e19da3c9,0x2e0ab3c76d076d9b3c9a2c39d39d1919,0xabd00ecd80fb980f076d7906bb3c676d,0xbd0b904f0abd00963c0e80f5b980f80f,0x4fb96904f8abd0004f04f004b1a3c0a,0x4f9b3cb9abd0aaf01b3cb980f80f990,0x50cb3c090f1e0fcd090f090f90f0004f,0xea2cea2c10eb3c0db3c8e0793e00e90f,0xc3e0886f0090f90f004bd6900ea2c6e0,0x1d16911c3c111011166115111ea2cea2,0x13e290e51d0e13d42f13d1113d129295,0xd13d2e51d86f18d1151d11118d111c9f,0x16ca2913d151d51da6f18d8caf292913,0x90e51d0e13d7fd13d292951d1eaf1daf,0x87c3c292913d13d7912e51dbaf18d3e2,0x692e012e079017d51e051d51d9c3c18d,0xef1d1e062f053d053d53d00ac3cf1d00,0x53d1e0f1df1d3e0f1df1d1e0d63c6e00,0xbc3c00053d53d0f1df1d003bcaf0053d,0xef1d53d053d53df5d0cc3cf1d000,0x6ff5d053d53d790f1d0f1df1d6af0f5d,0xd0099d00099d00099df1df1ddc3c03b9,0x1eb6f0d9f96d0000ec8d08fd0ec8d96,0xa2cb6fb6fdc3c03ba6f96d0c8dc8d790,0x1fc3c0039fa2cfa2c5ec3c0fa2c9fd0f,0xd3c93f067906969019990990b2c34e0,0x2e593f00b2c0001d3cfa2c0b2c14f663,0x1d669691011d1d7913d1d663e51dd50a,0x60e690066796696910d69192d3c9906d,0x69697d3c06d3c0883d3c1551e6696966,0x15bd129293e5bd2dd5bd791e1796e166,0x7ff12c113d3c129290e07f1d3cf12c1,0x88d3c5bd5bd791113a12929114912929,0x6d0690010550011292907f07f0bff12c,0x6feaf7d86d0d4f0f7d660303679bd3c8,0xcf7d2ada003036d3c2a1e086d86d3e01,0xcd3c86d000590f7df7d02a086d08d3,0xa2af7d2af5d00e86df7d059f7d2a2a30,0xa2af5d02a2a1e086d00f5d05986d590e,0x5d086d86d1bf0faf59f7df7d7902a2ad,0x24f9901987f00087f00087f087f2a2af,0x73c3920d24f20d96d00e24f0cad24fe9,0x7d3c20d0004b2c4b2c096d0e94b2c01,0xbfe924f24f79020d20d63d20d96d00,0x933b3ed3c0920d20d96d04b2c4b2c1bf,0x3c049d49d193933fd3c0949d49d09193,0x933880e3c0949d0193919394e3ec3ccb,0x33fddfdd0afdd09fdd2bf049d49d81d3,0xd34f191999099991e3fdd00efdd1903,0x3c034f34f191901e364e3c79034f34f1,0x5e3cfddfdd34f01901904e3fbeb3c0db,0x3c4b0d3915d9e3c034f34f91d1933888,0x93fce3c05b14f3341411919be3c993ae,0xe491e415dd91e3c415dafd40e15dde3c,0x4949fbbaf286fbbdbbd1418e3c47e3c1,0xd15dee3cbbd449415d42943a3a4bbd44,0x81f3c2bbdbbd44140f3c49494fe3c415,0xd20e15dd942e3c415d4494943dd415d4,0x4294443a3a444949bbd49493e40e4915,0xbf2bbdbbd4449494415d15d9949bbd24,0xe04dd0a0f0a0fa0f0079063e05bf0004,0xab2cab2c009e3c4e00ea0f502bf0a0f1,0xe03bee3ca0fa0f99000696900ab2c6e0,0x669698a3c033662e533b355ab2cab2c3,0x69697bf03386bf551e66969662e3647d,0x9198f3c99079333662e5333550a55566,0x669699a3c00333667979d1d6696910d6,0x3c0338889f3c551e669696362e366d1d,0x41665b79b0f69ef3c0345a6d666969df,0xfca3c244d96bf4a6da6d4a6da6d6641,0xa43a44929294141cf3c4bf3c1e29b0fb,0xb0f004c244a6da6d429b0fff3c4a6d43,0xf3c4a6d429291ea6d22e414a92929b0f,0x43a42929444942929b0f20e292e4d946,0x442929b0fb0f8bf244a6da6d7929443a,0x7bf044f0000e44f00044f44f990198e0,0x63d063d8e0df3c1e0eb2ceb2c00390,0xa5551e0eb2ceb2c000bff3c44f44f790,0x6696910d6979199903000663e505550,0x9660e6919066060e6919191e09967979,0xa2e5666969019008204c005566606696,0x979199906066969190001000663e5050,0xe669696660e6919190996796696910d6,0x19990cbf39b6d6669690191e08abf551,0x6db6ddfdb6db6d66a9101665b79cbd69,0x919bfa9204c1e29cbdcbd4949226fd9b,0xda929cbd49dbfb6d83a49494abfcbd1a,0x9a91a9a92929cbdcbd49492804cb6db6,0x49d9a9b6da929290eb6d49492efdb6da,0xaa929292e494a9bbfa929292cbdcbd49,0x2929cbdcbd49490cf2b6db6d9949a983,0x2c00ea2e00e40f0040f40f003ae0a9a9,0xbdbf40f40f9902a7e02a3e01c2c1c,0x1a04c19119913110a10911e01c2c1c2c,0x2d55d55d4c8f55d11661179102d110d,0xecf02d402d02dae3c4b3d8e155d55d0e,0x6f41155d55d3102d02dcbfb3d02d02d4,0xe04c1e143d1d04cecf02d02dc04cb3dc,0xe1443dd9114c443d4143d8f04c1154f1,0x2943a3a444949441daf21154f1293d41,0x1132d1e1e04c171d12cf54f1cf4443d4,0x9491e1491883c71dd971dd8f171d83cf,0x2932d3a32d4614cbe3c1eaf04d1132d4,0x1d25f71d171d814c32d4949714c71da9,0x999191119191383c2e71d0a19090e197,0x4d0e32d319914c1e1911c3c04d132d1,0x71d71d32d32d619790e1910d2e19ef3c,0x4c151c14c04d32d32d990e198a14c491,0x3cd9caa929ca35f1ca11140d693cf1f0,0xd14ca929ab29291e129291140d14a198,0x292940d8e14cca83aa929a949a9294]) s37_cfg s37_l_8 s37_n_8 rfl (by decide +kernel)
def s37_d_9_1 : List (List Nat) := decSt W_tab 289 [0x296d2d62d90149,0x24b2349ae1e3,0x1063ac9a09590905,0xe84955af2ba83,0xe8496fabc5705,0x84969e47845e5,0xe849559826b37,0xe84958eba1040,0xe84bdf2be9073,0x2972b268914a0d,0x24b2349ae426,0xe849559826b22,0xcdc32d0e6e0,0xcdc34413642,0x7572d1757e2,0xe849559a38a55,0xe84ce309eab3a,0xce93119f4be,0xe8496fabc5a68,0x84969e4784948,0xe84958338db7c,0xe84ce309ff3c1,0xce9311b3d45,0x162005d4b4f3028,0xcdc35b18906,0x7572e87aaa6,0x758ce514848,0x7572d14ca4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_9_1 : LevelNA s37_T 9 s37_d_9_1 := levelStepA_fast (nl := 425) (nx := s37_x_8) (decHints s37_P 1424 [0xca11ca140d1691514c111014c1115111,0x29291e140d1114a111a83c1a94ecabdf,0xa940da94a40d40da9024c0e40dce3c4a,0x8f555424ca940d40d324c4a8124ccaca,0xe69de3c4a6796696914a1483c663e5e,0x7966969724c4a8524cca1551e6696966,0x6a43a824c49111e4d9d94483d36f4313,0xc06adaa14c0334c6f459eaaaa929924c,0xf244456f40af6a4b2f40eaa524c2a124,0xaa441d46a6a4422dfb7c3c2caf6a6a7a,0xd24c5944aaaa4083cc24c34b24c6a6cf,0x714c059eaaaaa59034c4f24c6a4e24c4,0xa59aaaa624c2a2be14c0596a6ada592b,0x1d6a596a6a8af5922d22daaaa0e6a0ea,0x146a6adbf22d6a6afaf598c3c41d96f4,0x9e899491949234c41d6a6ad6f22daaaa,0xe9f0df0d63de904bc04ce9dbd0dd0de9,0xd45fd0dd0de9d0dd0d724c20d2bf14c0,0xa6f12df0de9f0df0d993ce94b1af3ed0,0x49f0df0dff3c12d0ef0d0bfe99c3c12d,0x7929629334c12df0df0d5b6cfd0dd0d1,0x4cb95e0de0db95e29eb424c1e297929,0xdb9e0de0d01d01d69b92b814c0b904bd,0x9a3da3da93cb94b783c3ee0d10fe0de0,0xd1292e01dee3ca3d01db901d01d1b3cb,0x1e1d911101d01d334ca3d5bb24ce0de0,0xdf55d4e141e1734ca91e102d1118534c,0x2d02dfe3c4b3d55d55d0e02d55d55d4d,0xd1e102d02d804cb3d02d02d4ecf02d40,0xd1a34cecf02d02d934cb3d834c455d55,0x4e34c443d1e48c34c154f1b34c141143,0x4294443a3a1e449496e443d21e43d2d9,0x4f54ff34c21e443d43d3154f22254f24,0x71d8144c132d14911b34c171d1044c25,0x4c0f3c49492e71dd90e71d494971d55f,0xd32d3a32d1e49004c04d0e32d480d834,0x8544c71d71d19132d32d2b80d2904d32,0xd1144c1c34c1ca1744c04d32d32d1e49,0xc4ad9a9caa9a90e293ecaf8fca291140,0xe2940d40d4a9844ca9a90e290e40d1f3,0x4ccaca61a983aa9a90e29a9a949a9a90,0x244c1d34c1ca11e2940d40db44c4a894,0xa9c44c0e40d2f3c4aa94eca09fca40d1,0xf44c4a8d44ccaca61a940da94a40d40d,0x54c4494d9d91e446f4148cfa940d40d,0x44c244834c4aaaaa94294154c6a443a4,0x4aa20e6aaa24465f4aa42b944c26a6a5,0xaaaa346a2226a24441d4446a6a1e422d,0x4c6a4554c4aaaa4454c4f6f26a6aacf2,0xa2ba44c41d6a6a644c22daaaa754c465,0xa36ad946a6a0cf22d6a6aaaaa0e6aaaa,0xcd0dd0d7e49954c41d6a6a854c22daaa,0xd3ed0df2fd0d2bb44c12df0df0d4b934,0xcfd0dd0d9949d949f0df0d8bf12d0ef0,0xd4ba34ce0de0d8e29bcf12df0df0d4ba,0x1d4bfa3d3ee0d03fe0d01d01d744ca3,0x1d01dbcfa3d4bf6fe0de0d7929d9292e,0x3134e13313d3d01ed3d03330a1091110,0xd00092d06e36179791e110d111999911,0xf4dc54c092d92db54c0331e1d3dd3d92,0x333000ef4d0a19090e19375f3f4d3f4d,0x193e3199933319300044d44d11901e19,0x33054c824cf4df4d00619790e1910d2e,0xd01e60d033360d60d0044d44d990e19,0x33da10d1e3fbac3c08d54c2b3c03336,0x164c033154c924c60d60d064c000f54c,0xe0b54c0003939de0990190264c010dda,0xea1d0085f0d2d0d2dd2d1e0164ca1d1,0x2dd2d36e0a1da1d2e0a1da1d002af000,0x55ae0ccf0007906000a1da1dacf6cfd,0xf0e2d0e2de2d264cb1d00692e0c54c00,0xb1db1d3e0b1db1d1e03af00eb1d1e020,0x464c5e3b1db1d00f6fb24ce2de2d32e0,0xed3d0ea59d3dd3d59d3d33564c92d333,0xc5988d0664c059bc3c05992d590d3d01,0x92d02a59f5d0764c092d59da92d5b3,0xd92d864c0c6f59d24c59d3dd3d3392d0,0xf4df4d33a64c44d3e3464c3e3964c092,0xe044d44d5b3c0004b3c1e00ef4dea2e0,0x44d44d1e0554ce24cf4df4d333e044d7,0xd01e60d060d60d33a64c33564c2e300,0x33e64c000d64c0ebcc3c08b64c6b3c06,0xfae3074c0dadaf64c0654cf24c60d60d,0xe02a3e00df0df00ea2e00e97f0097f97,0x8d3e00df0df00754c034c97f97f632aa,0xf64ca1d0864c0d2dd2d1e088d088d08,0x1d0ebdc3c0a1da1dd2d00ea1dd2dd2d0,0x174c0a1da1d854cd6fd2dd2d99030a,0x964c0e2de2d00f5d000274cf5d0f5d,0x1db1daaf00eb1de2d0e2de2d074cb1d0,0xb1d174c0954c234ce2de2d79030b1d0b,0xabd0abd096d000374c96d096d00b1d,0x99001e63f04af0ee8d06dd0ee8d0abd0,0x555e663f63f174c0bcf334ce8de8d790,0xe695bf2bd6969ab3c2bd8b5af3e513f5,0x6969374c2bddbccfeb424c55662]) s37_cfg s37_l_8 s37_n_8 rfl (by decide +kernel)
def s37_d_9 : List (List Nat) := (s37_d_9_0 ++ s37_d_9_1)
theorem s37_l_9 : LevelNA s37_T 9 s37_d_9 := (LevelNA_append s37_l_9_0 s37_l_9_1)
def s37_x_9 := toC16 s37_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_9 : 107 = s37_d_9.length := by decide +kernel
def s37_d_10 : List (List Nat) := decSt W_tab 289 [0xcdc32cd10b9,0xe8495597fe441,0xe8495861831b7,0xe84af54a80da7,0x7572d14dc44,0x4ca2dbafde769b,0xe84b0f471aa28,0xa9c7fda8d7f288,0x7a2c7a849cb331,0xe8495597fdd7c,0xcdc32cd12f9,0xe8495597fdd7f,0xcdc32ce593d,0xcdc343ea89f,0x7572d14ca3f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_10 : LevelNA s37_T 10 s37_d_10 := levelStepA_fast (nl := 107) (nx := s37_x_9) (decHints s37_P 808 [0xbd81d3874f47da7fa7fc0db9d81d8dbd,0x347d3a7fc0da8d381d8fbd47da7fc0de,0xed81dd8d3888fba7fc0db8d81da7fc0d,0x31d32ed0e31d0a0e31d3cd47da7fc0d4,0x66ed79d1d05d05d10d05d80ad9991d4e,0xd05d391d85cdd1d05d05d7ed91d34cd3,0x8f31d31d05d05d08f91d0b91d3d1d305,0xe31e4d9edd1d05d05d61f91d2ad38881,0x5c2c1034cd3e4d01ee4d03b381f3e4d1,0x2c06379791e310d10d1e3997e313ad01,0x2c5c2c09d01e34ad1e4de4d5c2c0005c,0xa3964f64f9999398b64f3964f91f05c,0x1a1f76d1e5d0e9917ed3964f64f3964f,0xd9999e5d9999c1fcb0ee5d31838f0e99,0x164f39e5de5d61797984fcbe5d110de5,0xe17d7979d1fcbe5de5d8cd1999988aed,0x9d4bd4bda1f99d9b5cd3e793e17dfbd0,0xd8889cd797917d17d4bd99d0e4bdbed9,0x1ad0a65679793e50cd5554bd4bd7ad99,0x6f1f679790e69ced87f0e796969187f1,0x88ded1556610d6797966996797969696,0x993a8d35df3395df6679796969eed87f,0x30e993333905df395df3b3bcd35df399,0x914f99993e30e994bbed014f14f33ccd,0x38dcd5df3914f0637933310d10d33999,0x65679792e53335512f014f14f3399993,0xe792e3663fd60e796969c1f0330a62fd,0xfd556610d610d6797966996797969690,0x5999939b8d5395667979696922f03384,0x32f60e7969bb9999008f0a6567979539,0x10d679792e99666fd679790ebb999966,0xd9d9166797969bb9999ecd088ad53966,0xfd687fd7913a3a10d18c4f99138fcd18,0xed149494ad1851f5ed9e9dd9d91d9d98,0x90e3adcd49ded15ad299cd293a13a3aa,0x3aaad4989fdd9d93a3a8ad493a3a4fd2,0xd98dad293a3acad4982ddd9d9bad293a,0x3a9ad493a3a5fd290e3a0fd495ed9f9d,0x3b1e3bfd293a3a4dd498afdd9d98d93a,0xa63793efdda3310d3dfd3993cfd3330a,0x6cd0332ad3ea00edaea033d8d3ea3eae,0xda033f5d333dada1e388d34b6ad0dada,0x3eaea382f0dada72f07b9fdeaeada000,0x88deaea0eda1eeab8f305fda3a8f3f4f,0x3b3dadaecd88ddada4be1ff5ddada7cd,0x6df7e99ffdf5ddada15f88d7b1ddeaea,0xd63d3b61f396df6df396df394ed6df39,0x90a9963d63d22f96d0e63d4b7ad96d63,0x92f0e7900f96d63d63d4b3b7baad6df3,0x9ed9c2c56959c2c53cd9c2c59c2c4e79,0x69ac2cac2c6912fabdac2c69d1fabd3b,0x2c6900fabd4b3b7bbad9c2c50a79ac2c,0xac]) s37_cfg s37_l_9 s37_n_9 rfl (by decide +kernel)
def s37_x_10 := toC16 s37_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_n_10 : 15 = s37_d_10.length := by decide +kernel
def s37_d_11 : List (List Nat) := decSt W_tab 289 [0xcdc32cd10b6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_11 : LevelNA s37_T 11 s37_d_11 := levelStepA_fast (nl := 15) (nx := s37_x_10) (decHints s37_P 38 [0x82ed7910d10d74f99898d5e0adbd0e0a,0x10d10da8d9910d10d0cd790e10dfbd99,0xd8d7910d10df9d99888b8d0a0a]) s37_cfg s37_l_10 s37_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowNA s37_R s37_T 12 := lowSearchA s37_B s37_l_11 (by decide +kernel)

def T_raw : Nat := 18445863760891482960
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s37_B (by change LowNA s37_R s37_T 12; exact s37_L) h hlt

end PEqualNP.Outside.L_lib_25201

theorem PEqualNP.Outside.L_lib_25201 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445863760891482960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25201.lower 11 h
  omega
