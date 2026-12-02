import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129848__k11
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
def W_tab : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0x5555555555555555,0xffff0000ffff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0xf000f000f000f000,0xffffaaaaffffaaaa,0xff00ff00ff00ff,0xffffccccffffcccc,0xeeeeeeeeeeeeeeee,0xffffff00ffffff00,0xffaaffaaffaaffaa],[0xff000000ff00,0x5500550055005500,0x5050505050505050,0xf0f00000f0f00000,0xf0f0c0c0f0f0c0c0,0xfcfcccccfcfccccc,0xa0a0a0a0a0a0a0a0,0xe0e0e0e0e0e0e0e0,0xaaffaaffaaffaaff,0xdcdcdcdcdcdcdcdc,0xffff00ffffff00ff,0xf0a0f0a0f0a0f0a0,0xfff0fff0fff0fff,0xf0f0f000f0f0f000,0xaaaa0000aaaa0000,0xfaaafaaafaaafaaa],[0xfffff000fffff000,0xf0f00000f0f0,0xc0c0c0c0c0c0c0c0,0xaaaaffaaaaaaffaa,0xfffff0f0fffff0f0,0xfafafafafafafafa,0xaa00aa00aa00aa00,0x555500005555,0xffff0f0fffff0f0f,0x5000500050005000,0xafafafafafafafaf,0xffff5500ffff5500,0xffffeeeeffffeeee,0xcc00cc00cc00cc00,0xff000000ff000000,0xfcfcfcfcfcfcfcfc],[0x5555505055555050,0x5555550055555500,0x333300003333,0xffaa0000ffaa,0xfcf0fcf0fcf0fcf0,0xff00f000ff00f000,0xff0fff0fff0fff0f,0x1111111111111111,0x5555000055550000,0x8888888888888888,0xfa00fa00fa00fa00,0xffffc0c0ffffc0c0,0xfc00fc00fc00fc00,0xffffa0a0ffffa0a0,0xffffffaaffffffaa,0xf0f0a0a0f0f0a0a0],[0xfafaaaaafafaaaaa,0xaaaa0000aaaa,0xf8f8f8f8f8f8f8f8,0xeeee0000eeee,0x303333303033333,0xddddccccddddcccc,0x5f0f5f0f5f0f5f0f,0xa0f0a0f0a0f0a0f0,0xf0f000f0f0f000f0,0xecececececececec,0xeeeecccceeeecccc,0xeeaaeeaaeeaaeeaa,0xffffcc00ffffcc00,0xf0000000f000,0xaaff0000aaff,0x5555005555550055],[0xeecceecceecceecc,0xffffaa00ffffaa00,0xeaeaeaeaeaeaeaea,0xa8a8a8a8a8a8a8a8,0xffaaaaaaffaaaaaa,0x1f1f1f1f1f1f1f1f,0xf0f0e0e0f0f0e0e0,0xf0a00000f0a0,0xe0e0c0c0e0e0c0c0,0x5454545454545454,0xfcfc0000fcfc,0xf0f3f3f0f0f3f3f,0xfaaa0000faaa,0x5555500055555000,0x5050500050505000,0xf0f05000f0f05000],[0x5505550555055505,0xa0a0f0a0a0a0f0a0,0xffffafafffffafaf,0xfcfc0000fcfc0000,0xfcfcf0f0fcfcf0f0,0xaaaaa0a0aaaaa0a0,0xffccccccffcccccc,0xffff5050ffff5050,0x4444444444444444,0xcccc0000cccc,0x2222222222222222,0xccccffccccccffcc,0xffff8888ffff8888,0xcccc0000cccc0000,0x55005500550055,0x5f0f00005f0f],[0xffff5000ffff5000,0xaaaafaaaaaaafaaa,0xdddddcdcdddddcdc,0x5500500055005000,0x5f5f0f0f5f5f0f0f,0xf0fafaf0f0fafaf,0xffffa0f0ffffa0f0,0xfafaaafafafaaafa,0x777700007777,0xffffe0e0ffffe0e0,0xffff1111ffff1111,0xe0c0e0c0e0c0e0c0,0xeaeac0c0eaeac0c0,0xeeaacc00eeaacc00,0xffffeaeaffffeaea,0xffffeeaaffffeeaa],[0xfffffaaafffffaaa,0xff00fa00ff00fa00,0xf0f0f0a0f0f0f0a0,0xffffaaffffffaaff,0x505000005050,0x1515151515151515,0x3f3f00003f3f,0x1155115511551155,0x33ff000033ff,0xfafaeaeafafaeaea,0xfc00cc00fc00cc00,0xf0c0c0c0f0c0c0c0,0xf5f0f5f0f5f0f5f0,0xf5f5f0f0f5f5f0f0,0xffff2222ffff2222,0xcccceeeecccceeee],[0xf0f0fafaf0f0fafa,0xaaaaeeeeaaaaeeee,0xee00ee00ee00ee00,0xeeee0000eeee0000,0xfffffafafffffafa,0xeeeeaaaaeeeeaaaa,0xff00cc00ff00cc00,0x3333000033330000,0xffffffff00000000]]

def s0_T : Nat := 10995706271387654296
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,128]
def s0_QM : List Nat := [1,2,4,32,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,4,1,2]]
def s0_d_3 : List (List Nat) := decSt W_tab 154 [0xdc0f5,0xbb1f,0x5e7a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 3 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 154 [0xb9e5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 5 [0x83810]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 9404222468949967490
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,128]
def s1_QM : List Nat := [1,4,8,16,32,64]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,5,2]]
def s1_d_3 : List (List Nat) := decSt W_tab 154 [0xbb50,0xb9e8,0x5e7a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 3 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 154 [0xb9e5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 5 [0x43210]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 795741901218843403
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,8]
def s2_QM : List Nat := [4,16,32,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 154 [0xb9e5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 154 [0xb9e5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 48414434739880108
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (71777214294589695,4,[0,1,2]) := mkSliceA (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SlicePropA s4_R s4_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceDA := [(71777214294589695,4,[0,1,2]),(14757395258967641292,4,[0,2,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 2 4095 4 12 4096 68736258049 281474976710655 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_4 : List (List Nat) := decSt W_tab 154 [0x1175f41,0x1175f30,0x11703c2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 3 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 154 [0x1175f2d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 9 [0x41301802]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 6 := lowSearchA s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 9403659510406480512
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SlicePropA s5_R s5_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[7,9,15],[0,1,2,3,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [128,512,32768]
def s5_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 1 8191 3 13 8192 67117057 549755813887 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := decSt W_tab 154 [0x1175f2d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelNA s5_T 5 s5_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x6e0]) s5_cfg (LevelNA_nil s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 6 := lowSearchA s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 12514849900987264429
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[]],[0,2,3,5,7],[1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [1,4,8,32,128]
def s6_QM : List Nat := [2,16,64]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_2 : List (List Nat) := decSt W_tab 154 [0x2851]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelNA s6_T 2 s6_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 1 = s6_d_2.length := by decide +kernel
def s6_d_3 : List (List Nat) := decSt W_tab 154 [0xbb50,0x115ff7,0xb9e8,0xbb1f,0x5e7a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 1) (nx := s6_x_2) (decHints s6_P 1 [0]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 5 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 154 [0xb9e5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 5) (nx := s6_x_3) (decHints s6_P 5 [0x88880]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 5 := lowSearchA s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 12167785958927542492
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (3689348814741910323,5,[2,0,3]) := mkSliceA (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceDA := [(3689348814741910323,5,[2,0,3]),(17361641481138401520,5,[0,1,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,0)]),(0,[]),(1,[(2,0,0)]),(0,[(2,2,0)]),(1,[(2,2,0)]),(1,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[2,3,4,6,7,11,13,15],[0,1,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,64,128,2048,8192,32768]
def s7_QM : List Nat := [1,2,32,256,512,1024,4096,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 6 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,5,7,6,0,3,2,4,8,9,10,11]]
def s7_d_4 : List (List Nat) := decSt W_tab 154 [0xa80f4181,0x6fd59c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 2 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 154 [0xa80f4139,0x2197bf02d,0xa80f4118,0x1175f30,0xa80f411e,0x6fd3ce]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 2) (nx := s7_x_4) (decHints s7_P 11 [0x85205264843]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 6 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 154 [0x1175f2d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 6) (nx := s7_x_5) (decHints s7_P 18 [0x83b110081b112e0881100]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 7 := lowSearchA s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 12310777428973234904
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (3689348814741910323,5,[0,3,2]) := mkSliceA (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceDA := [(3689348814741910323,5,[0,3,2])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,64,128,512,2048,8192,32768]
def s8_QM : List Nat := [1,2,4,32,256,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := decSt W_tab 154 [0x1175f2d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x5e0]) s8_cfg (LevelNA_nil s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 6 := lowSearchA s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 12306836719168826058
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (71777214294589695,4,[1,0,2]) := mkSliceA (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceDA := [(17361641481138401520,4,[0,1,3]),(71777214294589695,4,[1,0,2])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[1,3,6,7,9,11,13,15],[0,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,64,128,512,2048,8192,32768]
def s9_QM : List Nat := [1,4,16,32,256,1024,4096,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 2 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_4 : List (List Nat) := decSt W_tab 154 [0x1175f30,0x1176067]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 2 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 154 [0x1175f2d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 2) (nx := s9_x_4) (decHints s9_P 8 [0x80820080]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 6 := lowSearchA s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 12145267617188063372
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceDA := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[],[2]],[2,3,7,11,13,15],[0,1,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,8,128,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,32,64,256,512,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 0 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,5,2]]
def s10_d_4 : List (List Nat) := decSt W_tab 154 [0x1175f30,0x1176067,0x6fd3ce]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 3 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 154 [0x1175f2d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 4 [0x3280]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 6 := lowSearchA s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 12317251452223335151
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceDA := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[0,1,2,3,5,6,7,9,11,13,15],[4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [1,2,4,8,32,64,128,512,2048,8192,32768]
def s11_QM : List Nat := [16,256,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 0 31 11 5 32 1162219258676257 36028797018963967 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_4 : List (List Nat) := decSt W_tab 154 [0x1175f2d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 12153206091142454412
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (3472328296227680304,5,[0,4,3]) := mkSliceA (w := 4) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (3674993371882992384,5,[2,0,4]) := mkSliceA (w := 8) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (4919131752989213764,4,[3,2,4]) := mkSliceA (w := 2) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SlicePropA s12_R s12_T (93823560602965,4,[3,1,2]) := mkSliceA (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SlicePropA s12_R s12_T (264913582878960,4,[1,3,0]) := mkSliceA (w := 4) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SlicePropA s12_R s12_T (6148914691236517205,6,[3,1,2,4]) := mkSliceA (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SlicePropA s12_R s12_T (3689348814741910323,6,[2,0,4,3]) := mkSliceA (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SlicePropA s12_R s12_T (18374966859414961920,7,[0,1,2,4]) := mkSliceA (w := 8) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SlicePropA s12_R s12_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SlicePropA s12_R s12_T (281470681808895,6,[1,3,2,0]) := mkSliceA (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SlicePropA s12_R s12_T (17294086455919964160,5,[0,1,4]) := mkSliceA (w := 12) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SlicePropA s12_R s12_T (71777214294589695,6,[0,1,2,4]) := mkSliceA (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SlicePropA s12_R s12_T (14757395258967641292,5,[0,3,2,4]) := mkSliceA (w := 2) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceDA := [(3472328296227680304,5,[0,4,3]),(3674993371882992384,5,[2,0,4]),(4919131752989213764,4,[3,2,4]),(93823560602965,4,[3,1,2]),(264913582878960,4,[1,3,0]),(6148914691236517205,6,[3,1,2,4]),(3689348814741910323,6,[2,0,4,3]),(18374966859414961920,7,[0,1,2,4]),(17361641481138401520,6,[0,1,3,4]),(281470681808895,6,[1,3,2,0]),(17294086455919964160,5,[0,1,4]),(71777214294589695,6,[0,1,2,4]),(14757395258967641292,5,[0,3,2,4])]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(2,2,0)]),(1,[(2,2,0)]),(0,[(2,1,0)]),(7,[]),(8,[]),(9,[(2,1,0)]),(9,[]),(10,[]),(11,[]),(7,[(2,3,0)]),(10,[(2,2,0)]),(11,[(2,1,0)]),(11,[(2,3,0)]),(10,[(1,1,2)]),(11,[(2,0,0)]),(7,[(2,0,0)]),(10,[(2,0,0)]),(0,[(2,0,0)]),(8,[(2,0,0)]),(5,[(0,2,0)]),(1,[(2,1,0)]),(0,[(1,0,2)]),(10,[(2,1,0)]),(5,[(2,2,0)]),(11,[(2,2,0)]),(7,[(2,0,0),(2,3,0)]),(5,[(2,0,0)]),(6,[]),(7,[(1,0,3),(2,4,0)]),(12,[]),(6,[(2,1,0)]),(9,[(2,0,0)]),(7,[(1,0,3)]),(7,[(0,0,3)]),(0,[(1,2,1)]),(0,[(2,2,0)])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[2,3,7,10,11,12,14,15,19,21,27,29,31],[0,1,4,5,6,8,13,16,17,18,20,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,128,1024,2048,4096,16384,32768,524288,2097152,134217728,536870912,2147483648]
def s12_QM : List Nat := [1,2,16,32,64,256,8192,65536,131072,262144,1048576,33554432,67108864,268435456,1073741824]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 42 32767 13 15 32768 (ofL [35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[3,13,5,0,10,1,12,33,4,9,2,14,21,22,15,35],[16,24,20,8,7,6,18,23,28,29,37,11,26,17,25,32],[36,30,19,27,63,31,38,58,48,60,61,62,64,65,66,104],[106,184,198,42,45,47,53,54,56,57,69,73,74,75,78,84],[99,100,105,110,111,117,118,134,154,155,158,159,161,163,177,182],[183,192,195,199,200,202,208,43,46,59,68,71,72,76,83,85],[91,92,97,98,101,102,109,113,114,115,119,121,122,128,132,133],[135,139,140,142,143,145,152,156,162,167,168,174,179,181,185,188],[189,191,197,201,204,209,211,216,49,51,52,55,67,70,77,81],[82,86,87,88,89,90,108,112,120,123,126,127,129,130,131,136],[137,138,141,144,146,147,153,164,165,166,170,171,176,178,186,190],[193,196,205,207,210,213,41,44,50,79,80,93,95,96,103,107],[116,124,125,148,151,160,172,173,180,187,194,203,206,212,214,94],[149,150,157,169,175,215,217,218,219,220,222,228,229,230,231,234],[235,237,40,221,223,224,225,226,227,232,233,239,241,242,248,255],[257,267,268,270,271,272,273,274,275,279,281,282,283,284,295,297],[299,300,301,304,306,307,308,310,311,314,316,326,327,328,329,341],[346,347,348,355,356,359,360,361,362,363,364,370,378,379,380,381],[384,385,386,388,415,416,417,418,419,421,424,425,426,428,429,440],[441,442,445,446,459,460,469,39,236,238,240,243,244,245,246,249],[250,251,252,253,254,256,258,260,261,262,264,265,266,269,276,277],[278,280,285,286,287,288,289,290,291,292,293,294,296,298,302,303],[305,309,312,313,315,317,318,319,320,322,323,325,330,331,332,333],[334,335,336,338,342,343,345,349,350,351,352,353,357,369,371,372],[374,375,376,377,382,383,387,389,394,395,396,397,398,400,401,402],[406,407,408,409,412,413,414,420,422,423,427,430,431,432,433,434],[435,436,437,439,443,444,447,448,450,451,452,453,454,455,456,457],[458,461,462,463,464,466,467,470,471,472,34,247,259,263,321,324],[337,339,340,344,354,358,365,366,367,368,373,390,391,392,393,399],[403,404,405,410,411,438,449,465,468,473,474,475,476,477,478,479],[480,481]]
def s12_d_4 : List (List Nat) := decSt W_tab 154 [0x6fe7e0,0x8688f872]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 2 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 154 [0x8c3a3e9d,0x8d19293d,0x4533705ad,0x884f1ed0,0x8846cd98,0x8b53028f,0x15478b8d9,0x8ca9b3ed,0x990d325d,0x868dab46,0x43456d32,0x461939a3,0x7ba62ac47,0x8ab59695,0x8692bf25,0x49255cc7,0x492617dd,0x8688f85a,0x8c31ed34,0x43456742,0x3aae8d2ac,0x8997000a,0x218d63799,0x2189e7c57,0x2190f0793,0x8689b51a,0x43b70846,0x8651f9d8,0x22306292,0x8866a471,0x1755b127d,0x1758fed6f,0x171e3c0e6,0x1758fe942,0x33b821545da,0x7dbe8f393,0x7fd6f3e67,0xa80f756f,0xa80f433b,0xb329725f,0x8d181351,0x45335efc1,0x8aeace2b,0x8aaf1310,0x8aabd297,0x8846cd9e,0x2c231a759,0x8ca89e01,0x8d11362d,0x43138f797,0x43139b2ad,0x8688f85f,0x43456747,0x8688f860,0x8688fa2e,0x4532f129d,0x452bf40a7,0x452bffbbd,0x8ae3ee02,0x868c3a0b,0x868c479f,0xecd25e498,0x868adeb5,0x8653240c,0x434691eb,0x868c47a2,0x868c621a,0x868acaef,0x453c0df9,0x43468a19,0x14f78c5f7,0x43467d24,0x43b71555,0x43b70860,0x436d8fa5,0x8737c344,0x8ae3eba0,0x8737d981,0x8730e489,0x8689d90a,0x8ae3f705,0x712c33ef7,0x868913c0,0x8730c82f,0x86891422,0xa80f5cc5,0x8688f861,0x8ca16275,0x8688fa2f,0x8ca16443,0x8693786d,0x4994d217,0x49958d2d,0x1f7bdfb7f,0x8689cd99,0x865212f0,0x1f7bdfb82,0x8689145b,0x868ae385,0x865328dc,0x1f7bf63da,0x1f74fee89,0x1f7183347,0x1f788be83,0x86920430,0x87393406,0x86920412,0xa8184d1d,0x86ab57ad,0x5c3f4347f,0x5c3f3d7da,0x8688f851,0x86c6dd32,0x43ba4b11,0x8688f849,0x86521f92,0x22340167,0x8691a939,0x86522f36,0x8659ee90,0x8689218a,0x434d5c6f,0x8688f852,0x869205fe,0x873935d4,0x869205e0,0xa8184eeb,0x86ab57b0,0x5c3f4364d,0x5c3f3d9a8,0x8688fa1f,0x876e0d2a,0x44617b09,0x868920f0,0x866a9408,0x22db315f,0x87492204,0x86a1f210,0x87306c94,0x876acad0,0xa8f113db,0x38a095c3d,0x445e3b13,0x868acae3,0x445e381b,0x86534522,0x734139dc7,0x38a08ff98,0x22d7955f,0x86530fa1,0x22d79267,0x8688fa20,0x86a304f4,0x389998a47,0x8b8b7a06,0x38a09baae,0x668b5777,0x86c39add,0x668b547f,0x8689dad5,0x487ee7e5,0x86a3062b,0x3899a455d,0x8695a277,0x4ae3ed1d,0x26f89e3b,0x389628a1b,0x865de7ce,0xa7d884e7,0x295da373,0xf964b9af5,0x43458e0b,0x43456739,0xa0395ce5,0x52f12a81,0x8688f864,0x43459daf,0x434592db]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 2) (nx := s12_x_4) (decHints s12_P 3 [0x8b0db0d]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 178 = s12_d_5.length := by decide +kernel
def s12_d_6_0 : List (List Nat) := decSt W_tab 154 [0x1b4b297f5,0xb635a5c1,0xa80f418b,0x52c3fc84cd,0x50f449dc95,0x52c690f32a,0x142f2985fc9,0x51fd738e4d,0x99cea7a9dad,0x5154f5365d,0x884f1ecd,0x12f08488fed,0x5153376120,0x51532f0fe8,0x50f3663ede,0x651e2e3279,0x38c0bb20bb5,0x51534e2d79,0x1346731c2b5,0x38c0c55fb22,0x38c0baecb2e,0x38c2d351439,0x54dc5d7765,0x29a0a5412c5,0x50f05ebcc8,0x50f05a09da,0x50f138f45f,0x29a7db5589,0x50f4b951e5,0x12f0844f188,0x12f08403e9a,0x12f0adcfe4a,0x12ec7d06c29,0x5155cbd148,0x50f138f61c,0x651c00e9b7,0x651c01a4cd,0x9b11542914d,0x5152f82e1c,0x50ee6552f0,0x65192d468b,0x5280b0a2d0,0x66ab78966b,0x50f1390181,0x22109a45d05,0x2a2b20bdf3,0x51532f0fd6,0x50f138f453,0x65192d294e,0x2a2b20bafb,0x12f085aa7f5,0x50fe48b3ae,0x652910a749,0x4e2e2f93955,0x4e2e39d8567,0x4e2e39d28c2,0x4e2e2f5f8ce,0x29a507a051,0x12f084103bb,0x50eedbe8ca,0x6519a3dc65,0x33b61362cb1,0x64f81d92bb,0x221099fa9f9,0x2877c5ba43,0xde69895abd,0x8737d67f,0x92f1e2e0,0x7ba62aa79,0x69d0467017,0x51535b912d,0x516461a972,0x652a96c1e1,0x6763b3c8de7,0x6763b3c3142,0x5153748e36,0x6519a9a6a5,0x64f8235cfb,0xde5d2a33fd,0xde602d01bf,0xde602ca51a,0x106b2ba1b3d,0x52c3fb6ee1,0x106b5bc8c5a,0x10844fbc3e9,0x8692bc20,0x8692bd57,0x50f4452979,0x49255af9,0x899cc60f,0x52c3fb1377,0x89958bad,0x89952f08,0x218d46697,0x8995ea1e,0x52c3f4f02d,0x218d521ad,0x52c3bd34eb,0x2189d666b,0x52c3f43364,0x8688f836,0x142efc4a10c,0x4345671e,0x51534ee6c1,0x50f074cfd9,0x5163134982,0x50fe806e56,0x51535bedd1,0x51535c4a75,0x51534a3289,0x50f05ad3cb,0x50ee6543f7,0x515371a916,0x50eedecdea,0x50cd588440,0x4bb78b99c5d,0xa01c0625fcd,0xde69f8d00d,0xde5dda6ff9,0x6125000c9fd,0xa15eb2a536d,0x13037eebb4d,0x1079d5f9725,0xde7eadf491,0x4f83d6c694d,0x1079e038692,0x1079d5c569e,0x106d436a05a,0x4fc6caf70b5,0xde63a8ab05,0x29af56b2fd5,0xa2b00668bd5,0xde1e023e25,0x50fc1ea9a5,0xde5d23b078,0xde5d23b1af,0xde5d206fff,0xde5ede452a,0xde1bd1b309,0x50f05a09ca,0x171e3c047,0xde7ead9927,0xde8291d8ca,0xde1dfefd9e,0xde6872b575,0x515345dbf7,0x5160ae444a,0x50fc1b691e,0xde78fe1f55,0xde5d2aed45,0x12ff35c0fcf,0x12ff35bb32a,0xde5d4f79f9,0x4f7f8d9bdcf,0x4f7f8d9612a,0xde5dc7fe55,0xde5dc7a1b0,0xde5d2071bc,0xde5dc85cc6,0xde5d212cd2,0xde7ea775dd,0x51532fcc9e,0xe336308a9d,0x7cd1283ba4d,0x30ec0a4f62cc,0xde68aa14b2,0xe336302f32,0x7cd12835ee2,0xde5ce97190,0xde7e6fba9b,0x5152f8115c,0xde5d207d21,0xe160a0d115,0xa6780be66b5,0xde19dce1d3,0x50ee653894,0xde7ea6b914,0x51532f1017,0x51534cbaec,0x51532f1018,0x652b063731,0x4ba8e0d9cf0,0x4baaeec5a99,0x51532f1019,0x50ee70c794,0x50ee70c962,0x651938bcf7,0x50ee70c793,0x287eb5cf7b,0x1b4b2712c,0xa80f71d3,0x93615830,0x7fd6f3c99,0xbd6510d8,0x873083c4,0x6b1f854ab7,0xa80f416d,0x51534a3270,0x51532f101a,0x6529801c99,0x515e493f10,0x8742f81c,0xb3297091,0x6116554ca90,0x61186338839,0x51532f101b,0x65193cb803,0x875456dc,0x5157552a9d,0x106b9389245,0x29b3877c1f5,0x106b6d6722d,0x8aaf130d,0x106b2b397b8,0x106b2b0573f,0x10671619a49,0x50f05a09d5,0x5170ca9445,0x51578a0c2d,0x12f08477a01,0x5153364b34,0x51532f0fee,0x50f2bf0ee6,0x651d870281,0x106b2bad485,0x1303668a0b8,0x1303668454a,0x12f08403e95,0x106b35788f0,0x106b2b058fc,0x106d436a207,0x106d4375d1d,0x106b27958d0,0x106d3ffa1db,0x5152f81167,0x106b2b06461,0x109b630b855,0x1066f6cc913,0x50ee65389f,0x65192d293d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelNA s12_T 6 s12_d_6_0 := levelStepA_fast (nl := 178) (nx := s12_x_5) (decHints s12_P 468 [0xb02b93b001b091b0881e829083883883,0xd88803d38f8d19f2d32b2b0db0dc90b1,0xd826d616d3a88d0d488f2d09d0b0b8c0,0x292912b397bc9eb580b1814831401126,0x409ab09f0da98bb488fb0fb0b3290333,0x983ba936d2936d151115f0dcb09b9f0d,0xba0a01d19ba8baba511d595901d19595,0x29298989811d0bc98989820d898988fa,0xd4aca524a01ddb8550fb29fb298290fb,0xa840d0211ddb0050d59ca125985b5940,0x1dc90b40d05fa23dc9860d0aca158bad,0xb00196913d39813d89850d018956d892,0x20b23d00ab02b020d0820d00b46d019b,0x343d6a502b2512bb5acb390a1933d33d,0x91b1394bbb194131d11057a31a5043d6,0x118151841d051d2941d2903031d0e293,0x53d29f19753d28bc95a6ba959bb11151,0xb3666d66d3979192b3939cb89fb1341,0xba94929ab093b0882e0790aa32903329,0xe29cb09b961d40909ab0961da9992940,0x819d5999294599929295909929409980,0x6b9b0239ab09b929d4096b2b0961d19d,0x1b09d976d7091b0976da9991b70ba9a9,0x86d886d4b059991b70099009976d69b0,0x71d40b873d8896d30b63d7b371daa43d,0x7a8b6d83a0b73d29c6d6]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := decSt W_tab 154 [0x515332532d,0x651b21ff17,0x651b22ba2d,0x8d113328,0x8d11345f,0x54dc58c449,0x43138f5c9,0x29a0a4f5fa8,0x4532f0f98,0x4532f10cf,0x452bf3ed9,0x592eab6fe5,0x8ae3edff,0x50f28a94c8,0x50f05a09b5,0x50f05ac4c1,0x50ee6534ed,0x51fa977d58,0x29a5079617,0x8688f9fa,0x50f05a0b83,0x50f05a0ba9,0x868c3b9d,0x8688f9ed,0x8846cf18,0x50f05a0b77,0x453a3cf7,0x8689b503,0x50f05ac68d,0x453af80d,0x50ee6542ad,0x4345742d,0x14f77b00b,0x29a50796ec,0x43456738,0x5160e65b97,0x5160e5fef2,0x592ea82f5e,0x538d19e9ae,0x5157bb9483,0x8737c0da,0x8737c176,0x873084e3,0x8ae3e9d2,0x515335f195,0x51571a3138,0x50f287560c,0x50f2881122,0x51571a4775,0x50f2876171,0xa80f7ca7,0x57bde30ba8,0x91db3d98,0x712c33d29,0x2eab56f2e34,0x51532f0fc3,0x2eab56f3002,0x51532f1191,0x8730839b,0x2ead6f57907,0x5bcdcd7137,0x5bcdcd1492,0x5153615b6d,0x5e293e37b2,0x515cfb3d95,0x515cfae0f0,0x515cfb9c06,0x50f4b49ec8,0x86937568,0x8693769f,0x4994d049,0x12f08403e75,0x8688f834,0x12f0840f981,0x12f08093ed8,0x12f08404043,0x8688fa02,0x1f7bdef7d,0x1f7bd92d8,0x1f74e1d87,0x1f7be4dee,0x1f74ed89d,0x1f7171d5b,0x5153381ba9,0x87309277,0x50ee653ccc,0x831e86b7c6d,0x51532fd283,0x5152f817da,0x50ee653cae,0x65192d3049,0x5c3f43345,0x8689ba59,0x50ee653c10,0x8651ffb0,0x43456d8f,0x5153689d12,0x50eed5c1e6,0x65199db581,0x51532f27a8,0x51530689a8,0x57df325528,0x50cd4f783c,0x64f8176bd7,0x86890544,0x221099fa9e8,0x2877bf935f,0x65192e79f1,0x5153381d77,0x8730927a,0x50ee6652b8,0x831e86b7c70,0x51532f3021,0x515330e86f,0x5152f92dc6,0x50ee66529a,0x65192e4635,0x377e18e62f0,0x515330e7d5,0x5152f92d2c,0x65192e459b,0x632285e1f2,0x377e0e6d962,0x5c3f43348,0x868ad045,0x50ee6651fc,0x8653159c,0x4346837b,0x8730acf2,0x87632d20,0x515330ff4b,0x5152f944a2,0x50ee666976,0x65192e4031,0x8731fad2,0x868acade,0x515330e269,0xa81113e9,0x33b61368810,0x65192e3f97,0x92129ea0,0x33b61362e70,0x86530f9c,0x5152f92727,0xa7d958a7,0x38a095938,0x50ee664e5f,0x43467fdf,0x51532f1182,0x8688f9e1,0x65192e3f60,0x65192e3f18,0x65192e3f07,0x43467ce7,0x50ee6536af,0x2877c0a653,0xb446ce19b07,0x65199f0661,0x86c39ad8,0x515369b263,0xa849e3e3,0x8691a76b,0x38a095a6f,0x50eed6d99b,0x43b70b1b,0x51532fcc98,0x8689b4f7,0x65199eca65,0x65199eca74,0x65199eca54,0x65199eca43,0x43b70823,0x65193ba049,0x6500cb802b,0x7341287db,0x8659ecc2,0x38a08fdca,0x50cd5033e7,0x22306567,0x8651f9b5,0x64f81824c0,0x64f818248f,0x2230626f,0x8688f84a,0x50ee6d2921,0x434d5aa1,0x86a304f1,0x389998879,0x50ee65388e,0x2877c1bc70,0x2877c1bc50,0x86890bdf,0x65384db139,0xc73084f1,0x651960e645,0x65193917cd,0x6530777199,0x287eed8a23,0x435155ad,0x367a6f8edb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelNA s12_T 6 s12_d_6_1 := levelStepA_fast (nl := 178) (nx := s12_x_5) (decHints s12_P 863 [0xad6d390a5ba83d5959d6d3985b39a959,0x9d5949d8989883d3969897ad89893d8b,0x81d0aa3dbb50a4b59b3d59a3d3949595,0xd0931d34b1ab098b3d8b090b8b09090a,0x5a6b39d3d0b84991d09c3d3aa91d3371,0xa988870d39a969da983de9598b5b1d6d,0x8a98a959b1df9e3d349a3d70d0b59e6d,0xda9f6d59bb44959a1d4999c1d59e3d39,0xd0ae3dcb3eb55a5a88b1d094980ddbb3,0x9e90b893b1b92bb1d2b393deb81d5a04,0x9896bb9f6d09489b0909891bc1d09396,0x6829091d0e0b31815090bf3d39e989d0,0x9aa1bd1d62b341ddb2b324d0e1d29d1d,0x6b3aaa44d2a807d2962a2ac3d0e29790,0xe1da959d1d4a8a3a34daae1d83a3a51d,0xb488a96b39ab093b0880044d3924d55a,0x2b479239cb09b917d409ab0917da98b,0xbb45900e9927d99899d0fb82999da959,0x9594a857d5959854d81517d37d37d598,0x9f1d0a0a64d191e0a574d595964d195,0x54d1949854d84d0989874d0b1b09ab09,0xd7b57d97d5987d4a77d0877d04b00039,0x8b4d5064da4d08a4d049094d4a057d67,0xada8c4d6074d0fb0590bb4d10a7d594a,0x9c90bc4d65f1dc9c97b0a1bb4d150a0,0x32984dd3d792979c7d898b7d61ab099a,0x4b0e98b9d199ad7d5a77b2c7d5988d7d,0xad9a8802d852c9deb55ae7d08c9d09ad,0xd1b12d08b2db0db02b02deb12e4d19aa,0xd42d159d9d590b498a40d12d32d5ca02,0x52d69a980b0b32d219a905d194950d22,0x2bdb29908d8818d297997d79d0e290b,0x28d39bad000280d815d49a1d18d70d8a,0x238d48da1d88f9d2932d228d70de9d08,0x960e6d291b35d052d280d02bf9d9a42d,0x58d0ad1bf98a0598bb400990990858d2,0x82d4a4a855d31a29b4df9d85945da959,0xb72d1b829b1d35d68dc4d81b55d54929,0x85d0e5975d59bb449591adf9f6d8b490,0x6b72d801a62d75d92db7d87b55d1491a,0x4b90dab0490edaa2d4904b4b82d1981b,0x8d60a2df3d0f3d04b65d39490a9fb0a9,0x60db9c2dd4d8fb55d183898d0a4b54b6,0x93ad5a4b98d2932d195a1beb72d094b3,0xacb90d7b3b5c9d2dc9c5d52a5bcb82d1,0x14d4ad14dc9b92acb65dbb55c95aa8d5,0x975d0946b2b096bb97bd9cb68d62ac5d,0x99b6b85d19fb19b98d9a42d19fb16bb,0xd8119ad5d096b78d9b091b8d8989e2d1,0x5ad196b92d609e2de5d0989c8d096b95,0x52d19d8d6ade9e7dd8d1b5d4bf4d111,0xf5d7b1969f5d1097b2ad119116b3bd2d,0xf7d019ead0016d69897b1962b7ba2d19,0xfad0e0d006066c9ab093b0880002ba8d,0x3b4ad0bd039]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := (s12_d_6_0 ++ s12_d_6_1)
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := (LevelNA_append s12_l_6_0 s12_l_6_1)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 440 = s12_d_6.length := by decide +kernel
def s12_d_7 : List (List Nat) := decSt W_tab 154 [0x87480911,0x896be533e8d,0xe47447afd,0x106b357e3f8,0x65192d47bf,0x52c3f8e665,0x85c46a51df75,0x30ec0d2b726d,0x515337611d,0x30ec0d57f539,0x30ec0d5851dd,0x38c0c56568d,0x30ec0c48e965,0x50f05ebcc5,0x30ec0e7633f5,0x30f1ef25ebf5,0x12f0844f185,0x515333c2b8,0x515333c3ef,0x51532f0fca,0x5155cbcf7a,0x50f138f44e,0x30ec0d2320e9,0x651c00e7e9,0x5153497925,0x4e2e39d842d,0x50f05a09b9,0x2eab6165e31,0x12f08403e79,0x51532fd4eb,0x5152f81a42,0x50ee653f16,0x65192d32b1,0x85c47223c765,0x515b0c2e2d,0x92f1e2dd,0x515b05aaa8,0x69d0466e49,0x51534c01a1,0x6763b3c8cad,0x51532fde8b,0x5152f823e2,0x65192d3c51,0xde602d0085,0x106b5bce7c5,0x8692bc1d,0x52c3fb123d,0x899588a8,0x899589df,0x89952d3a,0x52c3f43349,0x218d464c9,0x515349d5c9,0x30ec0a5af441,0x30ec0a5eef4d,0x30ec0c443661,0x50f05a09c1,0x51532fd9bb,0x5152f81f12,0x50ee6543e6,0x85c46a4d3f95,0x85c4745111f5,0x85c46a4d4633,0x9e94ed77348d,0x1079e03e1fd,0x222cc7688fc8d,0x85c46a506ce5,0xde5d23b075,0xde7ead97ed,0x1c1be94448a8d,0x515345dabd,0x71080f402c68d,0x12ff35c0e95,0x4f7f8d9bc95,0xde5dc7fb50,0x85c46a4d2c5b,0xde5dc7fc87,0x85c46a4d2c5a,0xde5dc79fe2,0xde5d206fee,0xde7ea6b8f9,0x51532f0fba,0x51534cbae9,0x4ba8e0d9ced,0x30ec0a5af428,0x51532f22d8,0x30ec0a5af429,0x651938bb29,0x873083be,0x106b368889f,0x9361582d,0xbd6510d5,0x515d32f538,0x6b1f8548e9,0x51534a326d,0x8742f819,0x6116554ca8d,0x30ec0a5eef34,0x51532f2976,0x30ec0a5eef35,0x65193cb635,0x515364f9d5,0x875456d9,0x51532f4ff6,0x9e07e2e18965,0x106b2b397b5,0x9e07e2e58471,0x5153364b31,0x1303668a0b5,0x9e08034e480d,0x106b357e290,0x106b357e3c7,0x106b3578722,0x106b2b0572e,0x106d436a039,0x51532f0fc5,0x30ec0c443648,0x5153325028,0x515332515f,0x30ec0c443649,0x651b21fd49,0x8d113325,0x4532f0f95,0x50f28a94c5,0x50f05a09a8,0x868c3898,0x868c39cf,0x8688f81f,0x8846cd4a,0x50f05a09a9,0x453a3b29,0x5160e65a5d,0x51578a0025,0x8737c0d7,0x515335ee90,0x515335efc7,0x51571a2f6a,0x50f287543e,0x873083d0,0x91db3d95,0x1c13189ab9ed8,0x2eab616b990,0x2ead6f57739,0x5bcdcd6ffd,0x5e293e931d,0x515cfb3a90,0x515cfb3bc7,0x515cfadf22,0x86937565,0x12f08403e68,0x1f7bdec78,0x1f7bdedaf,0x1f7bd910a,0x1f74e1bb9,0x51532f0fa5,0x8688f814,0x51532fcab1,0x30ec0a4f6178,0x5152f81008,0x50ee6534dc,0x65192d2877,0x51532f11c9,0x51532f1173,0x51532f1172,0x8688f9e2,0x51532f1199,0x51532f1169,0x87308675,0x51532f1168,0x873029d0,0x8688f9dc,0x51532f1167,0xa80f42e7,0x30ec0a4f6345,0x65192d2a45,0x51532fcce1,0x51532fcd0e,0x8730e4e6,0x8689b4f2,0x51532fcc7d,0xa80ffdfd,0x51532f27a5,0x33b6136880d,0x65192d29ab,0x51530687da,0x92129cd2,0x33b61362ca2,0x8651f9b0,0x5152f8113b,0xa7d842bb,0x86890541,0x38a095935,0x50ee653873,0x434569f3,0x51532f0fb4,0x8688f813,0x65192d294c,0x65192d2974,0x65192d292c,0x65192d291b,0x434566fb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelNA s12_T 7 s12_d_7 := levelStepA_fast (nl := 440) (nx := s12_x_6) (decHints s12_P 3989 [0xe732e2f2d0554477225552e47b3e77e2,0xe31e73776e20083726b519bb1e541e31,0x83329883777b0d37f8d0583377225582,0x3b001b069ab00f2d81e0606829083297,0x852503d2906b51c0d5222c90b1b002b9,0x619cb327c0d372306d350b76700d5d0d,0xfa29297955801d336d38e0d3816d309d,0x33193916d139798820d7929193910d48,0x7921d3846d385bfa09426d306d13940d,0x43d5856d6b510d61e0d555679bb56796,0x1d292923b60d29829a929f0d27227588,0xb77961d837929283792a583352772885,0x29d792923b46d29792919d6192b47920,0x9881b29d351d2ab20d0919ad0d1e3488,0x682b0b76d553d230d3a101d5596d53b1,0x221d69cb097b00d1b083d6eb9bca6c6d,0x3293d337961939737935e21b0b2b866d,0x9d24b0199b040049d0b7294e2839d379,0xdb4130944111349d0919191cb3300885,0x110693d5401300414401361381d4136a,0x59d855290b37310191d001e101101919,0x369d41a41a48c3d32929291d33290b33,0x397a3b1970d131a1a210913a3d091e13,0xd1c3d7a7a217a117ab3d3a39d5a1d17a,0xb0bd3d00281d080069ab007ad1e06080,0x33014030144413e6d03012146679d000,0xb1392b44819433392b4479d091392b44,0x99298a292992299b1d09392b4433e3da,0x9680c1d59998f925999049e3da9990,0xb2ab0909b9c1d809b1dcb0e090b09ab8,0x204d39f3d7952539796192b4f6d7b222,0x39814d24b0199b02b400390b72922b2,0x114e1d5d1d29296b5eb5514d0b329750,0x4d006024d1d1d1a9a1911189d09f3d3,0x10007d852922698e1d00191bab080,0xb551817d555292928500ea834d24b04b,0xd51551507dab3e103d52927d5a9d5296,0x67d8850102847d1e154d537dab3e117,0x2949294a227b3e2011064d01e1191911,0x9f1d5974d292b2494905904937d49298,0xb1e5ba64d554d534d29ba85e584d0494,0x1144d1ad0deb6e1887d5577dba74d296,0x7d8502894d1177dbaf1d1a191e1a9dcb,0xb87d0ab0ab0bb01b27d00019b4dab01a,0xe697bc9bb000d00b7dab0c4d02b00690,0x792e26969a4d8997dc984d04b06957d0,0xd258ad268d7d797926c7d76192b4d4d6,0xa09db409110939c7d31981809c9d199a,0x2a0e855290b32977909098e4d6a0e096,0xb110909d7d30e0942a802d292922ae4d,0xa5b7a1b3a3b3b090b02d1a09809091ae,0x22d7aad3a812d7a4b23a7a7a13ab9d53,0x792552d721905d78d9d540632d472925,0x8298815d292927288f7d072922922929,0x1f9d139e9dfa3f7d096a38d19813928d,0xd000435d6372d6290028888848d4835d,0x194b0390b7000624268d10620890d682,0xd552d006678d1000875d01ad000cad28,0x28d518d00ea06892d0194b0095d10610,0x990048d2982962262ea008a2d02ad100,0x34d779850b72977960088a5d24904900,0xa8881ba5d25a2d55a92d32b4b62d2a29,0x91a44dd5d4884ad142b3b45da8d4c5de,0xdea8888b0ba0d2198d19a88d20d315d0,0xb2d212b65d30d525d3a7a39dad3b196a,0x2ab0ab0800adca00266fad66284b7b0b,0xad0002019399b040bd0b76003b7bd2d0,0x2d6197b2372783703b4b1b3ad0200abb,0x43337773722d2aad52bd83bbd71bd832,0xcd28b4a1bd2fbd278dbd837cbd19bb55,0xbd673bd1bf98a1b71bf99929cbd08a90,0xbd72b09d97bd9c92bd05bd6d9c9dbd64,0x4433221113e46bd1e3447e2c90bd9d93,0x2909663633791e30e296bd30b31cd011,0x9433392b4432d291392b44337909aa33,0x444337bd09392b44332cd291392b1e81,0x9186644338bd296663e4336664411866,0xd829292cda9290e9929992929201f1e2,0x92b09611f1e099bd59299929759298b,0x909b99bd7097bdcb1e09d9ab091cd80,0x3cd53905d6196b52b437219c9d5397ab,0x2b2e43e7d9d1b5392b44774cdcb321f7,0x197705d242d541f09392b447785cd539,0xd27b27861fcb3751f6b519bb52b43397,0x198a9492951f031f2b0edb2a95cd493c,0x4cd04b6d96961f6090b676cd49f9eb9b,0x6575b0bd9d96cd8b9696941f09d9d969,0x65554447768307066326196b52b43727,0x1f99000206655447771f06663e463e76,0x981f1397901bf98a0700f98294949007,0xd48b1f3139a1f333aafa6af7d91f3193,0xf6708d99d349f23b1f79688cd3d1f37c,0x822f359f3802f32b81f37819cb3336f1,0x6acd59cd6b542f102f5661b510d052d5,0xd29729a99cd295b7cd8292921e85552f,0xcd8329755833379298567767792988bc,0x3bcd719aacd3320d1a15da9d3343379e,0x7122f55aa30d7a25d53b1982f5888fcd,0x96b8cd09ca027d076667683bfcd5ccd,0x9779192b4796792920b2b0b8dcd769cb,0x197b23982b62f792979be1f0b79790e2,0xd198a949495908a929a98db2a98a9fb2,0xb5fb330a2a55a0a0b33734dd490ba93d,0x94b61b9b092b6190b6395dd835a3dd6,0xb6989e984dd199b095bb98bd9690bbb0,0xaa2fab3e119191fcb1e138dab11140d8,0xa1f092e1e9d091150dabd8c2f1e1b2fb,0x423f0911113f091103fabd8e2f1193e1,0x9136dd44411119119cb3333f2b3335d,0x593ba960d6a6a09443f139396a6a3094,0x3f6aadda90bf98886be2f48d8996aa2f,0x98993bf2f0ba97cdf9880ba96a73f6a6,0x4d33b2f9bfb5e388cdd9983fa9bddcb1,0x8fdd3393f5a5b7dd7b33303f9b5a62de,0xd1fe8d1158de7d1123de8d0e3b194e39,0x13348193e48a3f1193fe8d5b53f19811,0x6a1ed0911335b8dd1941111e345d0911,0xab098cd090ad09c2f4091398b092b309,0x2edcb092b09c3f090b1bddd090913f09,0xb0909b96b2b0981dd2f89e921d2b0e09,0x23f200b76001ed09b3fe90edb96b9dd3,0x3292979237936f3f08d3f0628194b039,0x29604f79332967446190b63736667933,0x66333faa3f1f72d6667dfb297929e6d3,0x206634faa79f7924f314f293e67969f6,0x84ed03ed400996dd494900014f8291e0,0xed42a333552a2a82d64d3d3f0b373730,0x2b3390d1e3f09094409444f2a6ed32a3,0xa3a11b3a3b1954f0912b34ed42e1324f,0x23a13a85ed4113a34f3a04f565d1f3f3,0x92b443364f0114433221112e41e3446e,0x33874f1392b44819433392b4468d0913,0x98b4f074f99259028a4f494f09392b44,0x98bb44984f2ba9590999929ab992a9f9,0xb09090b090964f80bb00966609997ed5,0xb40390b7608b09ab09b97ed40994f09c,0xf0b639797925560398c4f021964b0192,0x999829002067939e4f5297196192b4b9,0xed6b55fb32a5c4f2975049088ed4b08a,0x10989ed1911e4f31d4f091142a52a0b8,0xf58f4f3e142f51551595d093e156d509,0x9033d019c9f49006135f0525f091e115,0xd9f4900045f03b49084bf4f49491e05,0x59dedfb4b04905f4959049499cd0594a,0x50a2a55592d7b0a91d5e54949fed0eed,0x1dabd6e1551fd2a0fd0a2bbed6b5515f,0x90fdabd2bced19111acd0911188d093,0x25f0e9b09c969ab08041d00b5e6112fd,0x79e9f727b69692fd091fdc9fed019609,0xf2435f043f292299221af61939398f9f,0xa4f829829fbd3e22af4e3b197b288855,0xdb0b355f2929779b5f08885f29221939,0xbed7dda5d2974d4a2929f929292a585f,0xa48dd59991a95f43fd497fd224884fd2,0x591a1a51d1a1a091a5f81a1a38c5f1a1,0x9b495b3b19ab1984b4fd2ceda0d1af1d,0x2d8b597a53d7a7a3a165f7a5e5f49afd,0x66d00b5fdb0075f01b000602b3b5fd2b,0x9829a9298a1b3b6fd29dd84dda00c1d0,0x4af293af8af5f1bf9292291bf92f9222,0x7fd45f063f2906f222f96af049adda98,0x94908a929db227af02ba929a988816f2,0xd3e289af08afadda929a976f49856f24,0x900b6f08886f2922afda9b4f8298290c,0x200073f2922206f494900caf9900baf2,0x98a298a0e298a2949299929229088c6f,0xf8a298a298a0e29cfd1bf971bf9298a2,0x8edf93edf9bdd3dd29c6f294b56f2916,0xa9299929988efd4adfdf9729229ded4a,0xed99cdd59998f996f1a26ff6f049492b,0x17f9907f598f9993b9910f59bb459994,0xeed599edbcd859f91ad6f1a5b66f4bf9,0x36f4b4a27f7e498820f59dfdbb41a299,0xfdfb19eb249595edccd2b594a7ae6f7a,0xddcd2e047ffb0037f298a2082b20f59e,0xf067f057f001b5bffd6fed0da07ed0dd,0xdd4ddda9b7b3bd05b76f046f0f5f0877,0x9697f0b777960fda3b0b2bcfd6020dae,0xd96b1b090b1b0a7f2ad962ddc9ecdd9d,0x7daf791e833c9b9cfd788d90bd9c961d,0x798385771e8332979b7f83292798351e,0xfd0aaedc2d02d77d0ad1dce32a83297,0x3e5d7f2e5c7f1e58870f0adfd4fd4373,0x70f0aefd5fd6b5750a6edb5d12d0ac3d,0xd2a87dd92a5f7f5a2a3e7f2a2977983b,0xfd92b2b80fffd61fd2ac92ab92afddd2,0xb9d3dd98d90bd9b7fc9828fb918f2a08,0xfb900f6fd6d972ab90ed5dd97dc9e1d,0x4a8d6191917b21a377309141a3b0fc99,0x943734a8d2c5d169d48f14327fd144f4,0x48f00e09609609143f6f191198109440,0x91edab0909b9ab0970d699b09092b09,0x5f41d5d091e11e30913443446bb910f4,0x41111e3b8d09111334431e458f133fdc,0x3d5d09e2d14443468f09113307fd5f19,0x8d3e188f1e178f2e109091317f42e133,0xfe8d20f8fd19141fcde8dc8df4d63de,0x994d0e09198f9a092b3091a0948c0f7,0x8f0909c0feb30f62fd09ab090dd09e5d,0xdb968fab092b0958f09098b8f092b09a,0x990fb940f9fd6094096bb9a4d8924d71,0x2f5151e39faf0e39d8d7a17a73d5d0f8,0x1a1d96d587b78f1c7f5239afd7a154f7,0xfe5f390bf813a393982f5150e396ad3a,0xb53a7a3b191983939e0f3a88f1d7f527,0x63b3a1ddc9f5d3ae0f3a0e69d8f1f8f8,0xe8f692b3a19f2bc93a09f0e69cbfb50f,0x960fbfd64b19697bc98980da6dc92e69,0xada7d040919398b090b7092d0f89b0fc,0xe391bf390b6f8f09fb37f4609609609f,0x9ab3b47f0190b1e6094bd6680c6d0194,0x20c3f066669ab003bf8002bf06698f0,0x92b092b06b9667b0b09d94bf07bab08f,0x666b96092edcb09090b80c90bd957f7d,0x9e96bfd95bf019f0918f67f60e09c4d0,0x7bf0699b28f77f399b091b691bab0660,0xe0fcb095bd8083d03e6092ede99bfe98,0xc8f09eb0b87f00b6]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 201 = s12_d_7.length := by decide +kernel
def s12_d_8 : List (List Nat) := decSt W_tab 154 [0x51532f0fcc,0x515333c2b5,0x51532f0fa9,0x515b05aaa5,0x51532f0fb9,0x899588a5,0x51532f0fb1,0xde5dc7fb4d,0x51532f22d5,0x515d32f535,0x51532f2973,0x51532f4ff3,0x106b357e28d,0x5153325025,0x868c3895,0x515335ee8d,0x2eab616b98d,0x515cfb3a8d,0x1f7bdec75,0x51532f0f98,0x87308370,0x51532f0f9b,0x873084a7,0x51532f0f9a,0x87302802,0x8688f80e,0x51532f0f99,0xa80f4119]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelNA s12_T 8 s12_d_8 := levelStepA_fast (nl := 201) (nx := s12_x_7) (decHints s12_P 1176 [0xe73775e27228f2d1e2192b1e2b0d41e2,0xd0d523272203d05833771e25582e3ab1,0xd79626d6b53916d438cb0b7573700d2,0x530d320d7910d713d2fa511d301d388e,0x433e242e246d222192b1e260d22288ca,0x143d433d31e256d1021d40423d10b313,0xd1e41e34471e451d21124223241d031d,0x9111e43361d2111446819466d2b44453,0x915220e2b1e276d222422229d22219d0,0x191963d186d51e20e1910193b5b85191,0xd19a6d1996d519191573d212d0d271d0,0xad222893d191983d1d6d5c6d20e191b6,0x8a3d662959d2949d67e2192b1e242227,0xd200d266c3df0f91d0981d291e22e609,0xde0d79d708a1d6ea88d3d62273dea251,0x14d19ea9b004dea648f6d08b1d6ea8e6,0x37799d72717d044d634dea888889d219,0x5434331e7477a9d777197775b49d5554,0x514457d421e4337854d58341e7827d55,0x4d64819464d2b6e467d373747769d291,0x37777d72784d09151e437f1d29151447,0x9770e197797d77787d41e76b59d0e7b3,0xd7278a7d197b331e7894d0e7b33193b1,0x33363e719191e7b7d41e7665583377c4,0xd696d50b32979ab76658331e7d4d03e6,0x8b9d3638c7d6775767d37e0d792298a1,0xd612d502d3e7d7e4d296b53989ad5643,0x9ba3d19193b194117b239f0d3aad79f4,0x9410e1910e39c7d319193b1943139739,0x6d3842d1919143939d9d3822d19193b1,0x8f7d139d7d3431399bb3d423d52d1393,0x40f9d62601d38828d4bad3925d3818d4,0xb1e61343cad635d676b1d66b6d1053d,0xd158d46662d348d01e644408d1191966,0x436332e40ad424c1d6111421d4336645,0x90d6114433872d19455d42b418664e47,0x1968d397815660e1965d7b281011d544,0x5d175d51ad00e1966193b1940e0b6619,0x99ad6150e1904d61abfa566191939398,0x1919a2d62ad188d5895d1978d1986191,0x1d22213d2e2622b2a5d7b1e298d22272,0x6b22d2982994d298b89d222c6deb1e26,0x5d28d2d0b5d4988a0d2995d49072d049,0xd496b5b5bd4d494b5b37d2b8d28a8d2c,0x77727885ad49888e2d2b292d492b5b48,0x773777d1d85583310d2e767197397773,0x7573788dad5833e2d85582e3e7d77757,0x5d362d36bd9de1d7bd6d586d333d7fad,0x474cbd424881bd50bd39ba0d19788d57,0x3424d091114443d433dbd44819191e43,0x911339bb2d1114458d44428d1441e344,0x7b83d163d30d33bd40cd1434fbd4ebd0,0x4bd10bd39bc2d1942ad185d02d31307d,0xd51534dc3d18bca52cd4e191cd191988,0x76662683b4bd11bd59bb5d1919145d12,0x6693dab08040d01969bd0b664601f666,0x690d666098b3bf4d66669a7d094b44d6,0x3cd62b7bd695bd094b0bd8d0a2d61b66,0x4b47d39d693b3b7b50d03d684cd621f6,0x8bd694b1b4b0babd2d196698b05d695b]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_x_8 := toC16 s12_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_8 : 28 = s12_d_8.length := by decide +kernel
def s12_d_9 : List (List Nat) := decSt W_tab 154 [0x8730836d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_9 : LevelNA s12_T 9 s12_d_9 := levelStepA_fast (nl := 28) (nx := s12_x_8) (decHints s12_P 33 [0x8811d19888e0d1988888d0d198888b0d,0x8846d1988888810d19]) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 10 := lowSearchA s12_B s12_l_9 (by decide +kernel)

def s13_T : Nat := 18161605571433384972
def s13_R : List Nat := [0,1,2,3,4,5]
def s13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,2,6),(3,6,14),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (281470681808895,10,[3,1,5,0,2]) := mkSliceA (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceDA := [(281470681808895,10,[3,1,5,0,2])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[2,14,15,19,26,29,31,33,43,45],[0,6,13,18,23,24,32,34,41])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,16384,32768,524288,67108864,536870912,2147483648,8589934592,8796093022208,35184372088832]
def s13_QM : List Nat := [1,64,8192,262144,8388608,16777216,4294967296,17179869184,2199023255552]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_10 : List (List Nat) := decSt W_tab 154 [0xc0e18b11e0d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_10 : LevelNA s13_T 10 s13_d_10 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x1dfe0]) s13_cfg (LevelNA_nil s13_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 11 := lowSearchA s13_B s13_l_10 (by decide +kernel)

def T_raw : Nat := 18161605571433384972
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [3]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [11, 15]⟩], 16⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 11 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 11 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 11) s13_B (by change LowNA s13_R s13_T 11; exact s13_L) h hlt

end PEqualNP.Outside.V_meta_129848__k11

theorem PEqualNP.Outside.V_meta_129848__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18161605571433384972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18161605571433384972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129848__k11.upper, PEqualNP.Outside.V_meta_129848__k11.lower⟩
