import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124885__k14_aux


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)

def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)

def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'

variable {bop uop goal}

theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_cap_k {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    build bop uop goal k k av := by
  induction k generalizing nu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨_, _, a, ha, z, hz, tail⟩
    · exact Or.inl (build_mono_u (ih skip) (Nat.le_succ k))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_mono_u (ih tail) (Nat.le_succ k)⟩)
    · exact Or.inr (Or.inr ⟨k, rfl, a, ha, z, hz, ih tail⟩)

theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h

theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩

theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)

theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'

variable {bop uop goal}

theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2

lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩

lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩

theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               allowU)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  cases hnu : Nat.beq nu 0
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]

lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws hnc hwfc hfc
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive := fun _ => Bool)
          (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 9491722572

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM M)

lemma subRefute_cap_k {M k nu : ℕ} (h : SubRefute M k k) : SubRefute M k nu :=
  fun hb => h (build_cap_k hb)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    SubRefute M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (9491722572 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def inpw_0 : List W := mkInpw 29127 12612 []
abbrev fn_0 (k nu : ℕ) (s : St) : Bool := !noptF 29127 12612 16515 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 29127 12612 16515 0xfffff 0 0 5 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 5 1) = true := by decide +kernel
lemma sub_0 : SubRefute 29127 5 1 :=
  prove_submat chk_0 (ball_nil) ok_0
def inpw_1 : List W := mkInpw 45771 12360 []
abbrev fn_1 (k nu : ℕ) (s : St) : Bool := !noptF 45771 12360 33411 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_1 : checkNode 45771 12360 33411 0xfffff 0 0 5 [] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 5 1) = true := by decide +kernel
lemma sub_1 : SubRefute 45771 5 1 :=
  prove_submat chk_1 (ball_nil) ok_1
def inpw_2 : List W := mkInpw 54093 4428 []
abbrev fn_2 (k nu : ℕ) (s : St) : Bool := !noptF 54093 4428 49665 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 54093 4428 49665 0xfffff 0 0 5 [] inpw_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 5 1) = true := by decide +kernel
lemma sub_2 : SubRefute 54093 5 1 :=
  prove_submat chk_2 (ball_nil) ok_2
def inpw_3 : List W := mkInpw 58254 8460 []
abbrev fn_3 (k nu : ℕ) (s : St) : Bool := !noptF 58254 8460 49794 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_3 : checkNode 58254 8460 49794 0xfffff 0 0 5 [] inpw_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 5 1) = true := by decide +kernel
lemma sub_3 : SubRefute 58254 5 1 :=
  prove_submat chk_3 (ball_nil) ok_3
def inpw_4 : List W := mkInpw 5059776 4206656 []
abbrev fn_4 (k nu : ℕ) (s : St) : Bool := !noptF 5059776 4206656 853120 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_4 : checkNode 5059776 4206656 853120 0xfffff 0 0 5 [] inpw_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 5 1) = true := by decide +kernel
lemma sub_4 : SubRefute 5059776 5 1 :=
  prove_submat chk_4 (ball_nil) ok_4
def inpw_5 : List W := mkInpw 5506389 4194628 []
abbrev fn_5 (k nu : ℕ) (s : St) : Bool := !noptF 5506389 4194628 1311761 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 5506389 4194628 1311761 0xfffff 0 0 5 [] inpw_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 5 1) = true := by decide +kernel
lemma sub_5 : SubRefute 5506389 5 1 :=
  prove_submat chk_5 (ball_nil) ok_5
def inpw_6 : List W := mkInpw 5591061 4198404 []
abbrev fn_6 (k nu : ℕ) (s : St) : Bool := !noptF 5591061 4198404 1392657 0x3ffff 0 k nu s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_6 : checkNode 5591061 4198404 1392657 0x3ffff 0 0 4 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 4 1) = true := by decide +kernel
lemma sub_6 : SubRefute 5591061 4 1 :=
  prove_submat chk_6 (ball_nil) ok_6
def inpw_7 : List W := mkInpw 5592384 4198720 []
abbrev fn_7 (k nu : ℕ) (s : St) : Bool := !noptF 5592384 4198720 1393664 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_7 : checkNode 5592384 4198720 1393664 0xfffff 0 0 5 [] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 5 1) = true := by decide +kernel
lemma sub_7 : SubRefute 5592384 5 1 :=
  prove_submat chk_7 (ball_nil) ok_7
def inpw_8 : List W := mkInpw 5857302 4202500 []
abbrev fn_8 (k nu : ℕ) (s : St) : Bool := !noptF 5857302 4202500 1654802 0x3ffff 0 k nu s.ls s.pz s.ws
abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_8 : checkNode 5857302 4202500 1654802 0x3ffff 0 0 4 [] inpw_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8 : (rs_8).all (fn_8 4 1) = true := by decide +kernel
lemma sub_8 : SubRefute 5857302 4 1 :=
  prove_submat chk_8 (ball_nil) ok_8
def inpw_9 : List W := mkInpw 6656025 4198408 []
abbrev fn_9 (k nu : ℕ) (s : St) : Bool := !noptF 6656025 4198408 2457617 0x3ffff 0 k nu s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 6656025 4198408 2457617 0x3ffff 0 0 4 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 4 1) = true := by decide +kernel
lemma sub_9 : SubRefute 6656025 4 1 :=
  prove_submat chk_9 (ball_nil) ok_9
def inpw_10 : List W := mkInpw 7341852 4194572 []
abbrev fn_10 (k nu : ℕ) (s : St) : Bool := !noptF 7341852 4194572 3147280 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 7341852 4194572 3147280 0xfffff 0 0 5 [] inpw_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : (rs_10).all (fn_10 5 1) = true := by decide +kernel
lemma sub_10 : SubRefute 7341852 5 1 :=
  prove_submat chk_10 (ball_nil) ok_10
def inpw_11 : List W := mkInpw 9320640 8400960 []
abbrev fn_11 (k nu : ℕ) (s : St) : Bool := !noptF 9320640 8400960 919680 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_11 : checkNode 9320640 8400960 919680 0xfffff 0 0 5 [] inpw_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : (rs_11).all (fn_11 5 1) = true := by decide +kernel
lemma sub_11 : SubRefute 9320640 5 1 :=
  prove_submat chk_11 (ball_nil) ok_11
def inpw_12 : List W := mkInpw 9701733 8388932 []
abbrev fn_12 (k nu : ℕ) (s : St) : Bool := !noptF 9701733 8388932 1312801 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 9701733 8388932 1312801 0xfffff 0 0 5 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 5 1) = true := by decide +kernel
lemma sub_12 : SubRefute 9701733 5 1 :=
  prove_submat chk_12 (ball_nil) ok_12
def inpw_13 : List W := mkInpw 9850917 8392708 []
abbrev fn_13 (k nu : ℕ) (s : St) : Bool := !noptF 9850917 8392708 1458209 0x3ffff 0 k nu s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 9850917 8392708 1458209 0x3ffff 0 0 4 [] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 4 1) = true := by decide +kernel
lemma sub_13 : SubRefute 9850917 4 1 :=
  prove_submat chk_13 (ball_nil) ok_13
def inpw_14 : List W := mkInpw 9853248 8393024 []
abbrev fn_14 (k nu : ℕ) (s : St) : Bool := !noptF 9853248 8393024 1460224 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 9853248 8393024 1460224 0xfffff 0 0 5 [] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 5 1) = true := by decide +kernel
lemma sub_14 : SubRefute 9853248 5 1 :=
  prove_submat chk_14 (ball_nil) ok_14
def inpw_15 : List W := mkInpw 10915881 8392712 []
abbrev fn_15 (k nu : ℕ) (s : St) : Bool := !noptF 10915881 8392712 2523169 0x3ffff 0 k nu s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 10915881 8392712 2523169 0x3ffff 0 0 4 [] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 4 1) = true := by decide +kernel
lemma sub_15 : SubRefute 10915881 4 1 :=
  prove_submat chk_15 (ball_nil) ok_15
def inpw_16 : List W := mkInpw 11537196 8388876 []
abbrev fn_16 (k nu : ℕ) (s : St) : Bool := !noptF 11537196 8388876 3148320 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 11537196 8388876 3148320 0xfffff 0 0 5 [] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 5 1) = true := by decide +kernel
lemma sub_16 : SubRefute 11537196 5 1 :=
  prove_submat chk_16 (ball_nil) ok_16
def inpw_17 : List W := mkInpw 117469191 83898372 []
abbrev fn_17 (k nu : ℕ) (s : St) : Bool := !noptF 117469191 83898372 33570819 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 117469191 83898372 33570819 0xfffff 0 0 5 [] inpw_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : (rs_17).all (fn_17 5 1) = true := by decide +kernel
lemma sub_17 : SubRefute 117469191 5 1 :=
  prove_submat chk_17 (ball_nil) ok_17
def inpw_18 : List W := mkInpw 184594443 16789512 []
abbrev fn_18 (k nu : ℕ) (s : St) : Bool := !noptF 184594443 16789512 167804931 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 184594443 16789512 167804931 0xfffff 0 0 5 [] inpw_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : (rs_18).all (fn_18 5 1) = true := by decide +kernel
lemma sub_18 : SubRefute 184594443 5 1 :=
  prove_submat chk_18 (ball_nil) ok_18
def inpw_19 : List W := mkInpw 218157069 83890188 []
abbrev fn_19 (k nu : ℕ) (s : St) : Bool := !noptF 218157069 83890188 134266881 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_19 : checkNode 218157069 83890188 134266881 0xfffff 0 0 5 [] inpw_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 5 1) = true := by decide +kernel
lemma sub_19 : SubRefute 218157069 5 1 :=
  prove_submat chk_19 (ball_nil) ok_19
def inpw_20 : List W := mkInpw 234938382 67117068 []
abbrev fn_20 (k nu : ℕ) (s : St) : Bool := !noptF 234938382 67117068 167821314 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_20 : checkNode 234938382 67117068 167821314 0xfffff 0 0 5 [] inpw_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20 : (rs_20).all (fn_20 5 1) = true := by decide +kernel
lemma sub_20 : SubRefute 234938382 5 1 :=
  prove_submat chk_20 (ball_nil) ok_20
def inpw_21 : List W := mkInpw 323825664 289419264 []
abbrev fn_21 (k nu : ℕ) (s : St) : Bool := !noptF 323825664 289419264 34406400 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_21 : checkNode 323825664 289419264 34406400 0xfffff 0 0 5 [] inpw_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 5 1) = true := by decide +kernel
lemma sub_21 : SubRefute 323825664 5 1 :=
  prove_submat chk_21 (ball_nil) ok_21
def inpw_22 : List W := mkInpw 369188886 335552516 []
abbrev fn_22 (k nu : ℕ) (s : St) : Bool := !noptF 369188886 335552516 33636370 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 369188886 335552516 33636370 0xfffff 0 0 5 [] inpw_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 5 1) = true := by decide +kernel
lemma sub_22 : SubRefute 369188886 5 1 :=
  prove_submat chk_22 (ball_nil) ok_22
def inpw_23 : List W := mkInpw 369190272 335552768 []
abbrev fn_23 (k nu : ℕ) (s : St) : Bool := !noptF 369190272 335552768 33637504 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_23 : checkNode 369190272 335552768 33637504 0xfffff 0 0 5 [] inpw_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 5 1) = true := by decide +kernel
lemma sub_23 : SubRefute 369190272 5 1 :=
  prove_submat chk_23 (ball_nil) ok_23
def inpw_24 : List W := mkInpw 419432025 285212744 []
abbrev fn_24 (k nu : ℕ) (s : St) : Bool := !noptF 419432025 285212744 134219281 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_24 : checkNode 419432025 285212744 134219281 0xfffff 0 0 5 [] inpw_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 5 1) = true := by decide +kernel
lemma sub_24 : SubRefute 419432025 5 1 :=
  prove_submat chk_24 (ball_nil) ok_24
def inpw_25 : List W := mkInpw 419532825 285216776 []
abbrev fn_25 (k nu : ℕ) (s : St) : Bool := !noptF 419532825 285216776 134316049 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_25 : checkNode 419532825 285216776 134316049 0xfffff 0 0 5 [] inpw_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : (rs_25).all (fn_25 5 1) = true := by decide +kernel
lemma sub_25 : SubRefute 419532825 5 1 :=
  prove_submat chk_25 (ball_nil) ok_25
def inpw_26 : List W := mkInpw 425984025 289406984 []
abbrev fn_26 (k nu : ℕ) (s : St) : Bool := !noptF 425984025 289406984 136577041 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_26 : checkNode 425984025 289406984 136577041 0xfffff 0 0 5 [] inpw_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 5 1) = true := by decide +kernel
lemma sub_26 : SubRefute 425984025 5 1 :=
  prove_submat chk_26 (ball_nil) ok_26
def inpw_27 : List W := mkInpw 477102108 339738636 []
abbrev fn_27 (k nu : ℕ) (s : St) : Bool := !noptF 477102108 339738636 137363472 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 477102108 339738636 137363472 0xfffff 0 0 5 [] inpw_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : (rs_27).all (fn_27 5 1) = true := by decide +kernel
lemma sub_27 : SubRefute 477102108 5 1 :=
  prove_submat chk_27 (ball_nil) ok_27
def inpw_28 : List W := mkInpw 596520960 562049024 []
abbrev fn_28 (k nu : ℕ) (s : St) : Bool := !noptF 596520960 562049024 34471936 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_28 : checkNode 596520960 562049024 34471936 0xfffff 0 0 5 [] inpw_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28 : (rs_28).all (fn_28 5 1) = true := by decide +kernel
lemma sub_28 : SubRefute 596520960 5 1 :=
  prove_submat chk_28 (ball_nil) ok_28
def inpw_29 : List W := mkInpw 637689894 603987972 []
abbrev fn_29 (k nu : ℕ) (s : St) : Bool := !noptF 637689894 603987972 33701922 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_29 : checkNode 637689894 603987972 33701922 0xfffff 0 0 5 [] inpw_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29 : (rs_29).all (fn_29 5 1) = true := by decide +kernel
lemma sub_29 : SubRefute 637689894 5 1 :=
  prove_submat chk_29 (ball_nil) ok_29
def inpw_30 : List W := mkInpw 637692288 603988224 []
abbrev fn_30 (k nu : ℕ) (s : St) : Bool := !noptF 637692288 603988224 33704064 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_30 : List St := (inpw_30.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_30 : checkNode 637692288 603988224 33704064 0xfffff 0 0 5 [] inpw_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_30 : (rs_30).all (fn_30 5 1) = true := by decide +kernel
lemma sub_30 : SubRefute 637692288 5 1 :=
  prove_submat chk_30 (ball_nil) ok_30
def inpw_31 : List W := mkInpw 687868521 553648200 []
abbrev fn_31 (k nu : ℕ) (s : St) : Bool := !noptF 687868521 553648200 134220321 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_31 : checkNode 687868521 553648200 134220321 0xfffff 0 0 5 [] inpw_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : (rs_31).all (fn_31 5 1) = true := by decide +kernel
lemma sub_31 : SubRefute 687868521 5 1 :=
  prove_submat chk_31 (ball_nil) ok_31
def inpw_32 : List W := mkInpw 688033833 553652232 []
abbrev fn_32 (k nu : ℕ) (s : St) : Bool := !noptF 688033833 553652232 134381601 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_32 : List St := (inpw_32.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_32 : checkNode 688033833 553652232 134381601 0xfffff 0 0 5 [] inpw_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_32 : (rs_32).all (fn_32 5 1) = true := by decide +kernel
lemma sub_32 : SubRefute 688033833 5 1 :=
  prove_submat chk_32 (ball_nil) ok_32
def inpw_33 : List W := mkInpw 698613801 562036744 []
abbrev fn_33 (k nu : ℕ) (s : St) : Bool := !noptF 698613801 562036744 136577057 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_33 : checkNode 698613801 562036744 136577057 0xfffff 0 0 5 [] inpw_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_33 : (rs_33).all (fn_33 5 1) = true := by decide +kernel
lemma sub_33 : SubRefute 698613801 5 1 :=
  prove_submat chk_33 (ball_nil) ok_33
def inpw_34 : List W := mkInpw 749731884 612368396 []
abbrev fn_34 (k nu : ℕ) (s : St) : Bool := !noptF 749731884 612368396 137363488 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_34 : List St := (inpw_34.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_34 : checkNode 749731884 612368396 137363488 0xfffff 0 0 5 [] inpw_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_34 : (rs_34).all (fn_34 5 1) = true := by decide +kernel
lemma sub_34 : SubRefute 749731884 5 1 :=
  prove_submat chk_34 (ball_nil) ok_34
def inpw_35 : List W := mkInpw 11811205824 8589946944 []
abbrev fn_35 (k nu : ℕ) (s : St) : Bool := !noptF 11811205824 8589946944 3221258880 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_35 : checkNode 11811205824 8589946944 3221258880 0xfffff 0 0 5 [] inpw_35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_35 : (rs_35).all (fn_35 5 1) = true := by decide +kernel
lemma sub_35 : SubRefute 11811205824 5 1 :=
  prove_submat chk_35 (ball_nil) ok_35
def inpw_36 : List W := mkInpw 11995754496 8606724096 []
abbrev fn_36 (k nu : ℕ) (s : St) : Bool := !noptF 11995754496 8606724096 3389030400 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_36 : checkNode 11995754496 8606724096 3389030400 0xfffff 0 0 5 [] inpw_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_36 : (rs_36).all (fn_36 5 1) = true := by decide +kernel
lemma sub_36 : SubRefute 11995754496 5 1 :=
  prove_submat chk_36 (ball_nil) ok_36
def inpw_37 : List W := mkInpw 13958644557 8589934924 []
abbrev fn_37 (k nu : ℕ) (s : St) : Bool := !noptF 13958644557 8589934924 5368709633 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_37 : checkNode 13958644557 8589934924 5368709633 0xfffff 0 0 5 [] inpw_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : (rs_37).all (fn_37 5 1) = true := by decide +kernel
lemma sub_37 : SubRefute 13958644557 5 1 :=
  prove_submat chk_37 (ball_nil) ok_37
def inpw_38 : List W := mkInpw 13958696973 8589938700 []
abbrev fn_38 (k nu : ℕ) (s : St) : Bool := !noptF 13958696973 8589938700 5368758273 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_38 : checkNode 13958696973 8589938700 5368758273 0xfffff 0 0 5 [] inpw_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : (rs_38).all (fn_38 5 1) = true := by decide +kernel
lemma sub_38 : SubRefute 13958696973 5 1 :=
  prove_submat chk_38 (ball_nil) ok_38
def inpw_39 : List W := mkInpw 13958697792 8589939008 []
abbrev fn_39 (k nu : ℕ) (s : St) : Bool := !noptF 13958697792 8589939008 5368758784 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_39 : List St := (inpw_39.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_39 : checkNode 13958697792 8589939008 5368758784 0xfffff 0 0 5 [] inpw_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_39 : (rs_39).all (fn_39 5 1) = true := by decide +kernel
lemma sub_39 : SubRefute 13958697792 5 1 :=
  prove_submat chk_39 (ball_nil) ok_39
def inpw_40 : List W := mkInpw 14176747533 8673820684 []
abbrev fn_40 (k nu : ℕ) (s : St) : Bool := !noptF 14176747533 8673820684 5502926849 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_40 : checkNode 14176747533 8673820684 5502926849 0xfffff 0 0 5 [] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 5 1) = true := by decide +kernel
lemma sub_40 : SubRefute 14176747533 5 1 :=
  prove_submat chk_40 (ball_nil) ok_40
def inpw_41 : List W := mkInpw 14176800768 8673824768 []
abbrev fn_41 (k nu : ℕ) (s : St) : Bool := !noptF 14176800768 8673824768 5502976000 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_41 : checkNode 14176800768 8673824768 5502976000 0xfffff 0 0 5 [] inpw_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : (rs_41).all (fn_41 5 1) = true := by decide +kernel
lemma sub_41 : SubRefute 14176800768 5 1 :=
  prove_submat chk_41 (ball_nil) ok_41
def inpw_42 : List W := mkInpw 15032443776 8589943040 []
abbrev fn_42 (k nu : ℕ) (s : St) : Bool := !noptF 15032443776 8589943040 6442500736 0x3ffff 0 k nu s.ls s.pz s.ws
abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_42 : checkNode 15032443776 8589943040 6442500736 0x3ffff 0 0 4 [] inpw_42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_42 : (rs_42).all (fn_42 4 1) = true := by decide +kernel
lemma sub_42 : SubRefute 15032443776 4 1 :=
  prove_submat chk_42 (ball_nil) ok_42
def inpw_43 : List W := mkInpw 15267323904 8657051648 []
abbrev fn_43 (k nu : ℕ) (s : St) : Bool := !noptF 15267323904 8657051648 6610272256 0x3ffff 0 k nu s.ls s.pz s.ws
abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_43 : checkNode 15267323904 8657051648 6610272256 0x3ffff 0 0 4 [] inpw_43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_43 : (rs_43).all (fn_43 4 1) = true := by decide +kernel
lemma sub_43 : SubRefute 15267323904 4 1 :=
  prove_submat chk_43 (ball_nil) ok_43
def inpw_44 : List W := mkInpw 26850100800 8594128960 []
abbrev fn_44 (k nu : ℕ) (s : St) : Bool := !noptF 26850100800 8594128960 18255971840 0x3ffff 0 k nu s.ls s.pz s.ws
abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_44 : checkNode 26850100800 8594128960 18255971840 0x3ffff 0 0 4 [] inpw_44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_44 : (rs_44).all (fn_44 4 1) = true := by decide +kernel
lemma sub_44 : SubRefute 26850100800 4 1 :=
  prove_submat chk_44 (ball_nil) ok_44
def inpw_45 : List W := mkInpw 26850201600 8594132992 []
abbrev fn_45 (k nu : ℕ) (s : St) : Bool := !noptF 26850201600 8594132992 18256068608 0x3ffff 0 k nu s.ls s.pz s.ws
abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_45 : checkNode 26850201600 8594132992 18256068608 0x3ffff 0 0 4 [] inpw_45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : (rs_45).all (fn_45 4 1) = true := by decide +kernel
lemma sub_45 : SubRefute 26850201600 4 1 :=
  prove_submat chk_45 (ball_nil) ok_45
def inpw_46 : List W := mkInpw 27263078400 8875151360 []
abbrev fn_46 (k nu : ℕ) (s : St) : Bool := !noptF 27263078400 8875151360 18387927040 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_46 : checkNode 27263078400 8875151360 18387927040 0xfffff 0 0 5 [] inpw_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_46 : (rs_46).all (fn_46 5 1) = true := by decide +kernel
lemma sub_46 : SubRefute 27263078400 5 1 :=
  prove_submat chk_46 (ball_nil) ok_46
def inpw_47 : List W := mkInpw 30072111132 8594128908 []
abbrev fn_47 (k nu : ℕ) (s : St) : Bool := !noptF 30072111132 8594128908 21477982224 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 30072111132 8594128908 21477982224 0xfffff 0 0 5 [] inpw_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : (rs_47).all (fn_47 5 1) = true := by decide +kernel
lemma sub_47 : SubRefute 30072111132 5 1 :=
  prove_submat chk_47 (ball_nil) ok_47
def inpw_48 : List W := mkInpw 30534533148 8925478924 []
abbrev fn_48 (k nu : ℕ) (s : St) : Bool := !noptF 30534533148 8925478924 21609054224 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_48 : checkNode 30534533148 8925478924 21609054224 0xfffff 0 0 5 [] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : (rs_48).all (fn_48 5 1) = true := by decide +kernel
lemma sub_48 : SubRefute 30534533148 5 1 :=
  prove_submat chk_48 (ball_nil) ok_48
def inpw_49 : List W := mkInpw 30534534912 8925479168 []
abbrev fn_49 (k nu : ℕ) (s : St) : Bool := !noptF 30534534912 8925479168 21609055744 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 30534534912 8925479168 21609055744 0xfffff 0 0 5 [] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : (rs_49).all (fn_49 5 1) = true := by decide +kernel
lemma sub_49 : SubRefute 30534534912 5 1 :=
  prove_submat chk_49 (ball_nil) ok_49
def inpw_50 : List W := mkInpw 30541873152 8929673216 []
abbrev fn_50 (k nu : ℕ) (s : St) : Bool := !noptF 30541873152 8929673216 21612199936 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 30541873152 8929673216 21612199936 0xfffff 0 0 5 [] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 5 1) = true := by decide +kernel
lemma sub_50 : SubRefute 30541873152 5 1 :=
  prove_submat chk_50 (ball_nil) ok_50
def inpw_51 : List W := mkInpw 44711448576 9143586816 []
abbrev fn_51 (k nu : ℕ) (s : St) : Bool := !noptF 44711448576 9143586816 35567861760 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_51 : checkNode 44711448576 9143586816 35567861760 0xfffff 0 0 5 [] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 5 1) = true := by decide +kernel
lemma sub_51 : SubRefute 44711448576 5 1 :=
  prove_submat chk_51 (ball_nil) ok_51
def inpw_52 : List W := mkInpw 47256174636 8598323212 []
abbrev fn_52 (k nu : ℕ) (s : St) : Bool := !noptF 47256174636 8598323212 38657851424 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 47256174636 8598323212 38657851424 0xfffff 0 0 5 [] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 5 1) = true := by decide +kernel
lemma sub_52 : SubRefute 47256174636 5 1 :=
  prove_submat chk_52 (ball_nil) ok_52
def inpw_53 : List W := mkInpw 47982837804 9193914380 []
abbrev fn_53 (k nu : ℕ) (s : St) : Bool := !noptF 47982837804 9193914380 38788923424 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 47982837804 9193914380 38788923424 0xfffff 0 0 5 [] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 5 1) = true := by decide +kernel
lemma sub_53 : SubRefute 47982837804 5 1 :=
  prove_submat chk_53 (ball_nil) ok_53
def inpw_54 : List W := mkInpw 47994372096 9202302976 []
abbrev fn_54 (k nu : ℕ) (s : St) : Bool := !noptF 47994372096 9202302976 38792069120 0xfffff 0 k nu s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 47994372096 9202302976 38792069120 0xfffff 0 0 5 [] inpw_54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : (rs_54).all (fn_54 5 1) = true := by decide +kernel
lemma sub_54 : SubRefute 47994372096 5 1 :=
  prove_submat chk_54 (ball_nil) ok_54
def inpw_55 : List W := mkInpw 62415 12620 [(0x71c7,6),(0xb2cb,6),(0xd34d,6),(0xe38e,6)]
abbrev fn_55 (k nu : ℕ) (s : St) : Bool := !noptF 62415 12620 49795 0xfffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 62415 12620 49795 0xfffffffff 8521760 8788065 7 [(0x71c7,6),(0xb2cb,6),(0xd34d,6),(0xe38e,6)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 7 1) = true := by decide +kernel
lemma sub_55 : SubRefute 62415 7 1 :=
  prove_submat chk_55 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_3 (ball_nil))))) ok_55
def inpw_56 : List W := mkInpw 95703 12612 [(0x71c7,6)]
abbrev fn_56 (k nu : ℕ) (s : St) : Bool := !noptF 95703 12612 83091 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 95703 12612 83091 0x7ffffffff 32 32 6 [(0x71c7,6)] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : (rs_56).all (fn_56 6 1) = true := by decide +kernel
lemma sub_56 : SubRefute 95703 6 1 :=
  prove_submat chk_56 (ball_cons sub_0 (ball_nil)) ok_56
def inpw_57 : List W := mkInpw 120669 4428 [(0xd34d,6)]
abbrev fn_57 (k nu : ℕ) (s : St) : Bool := !noptF 120669 4428 116241 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 120669 4428 116241 0x7ffffffff 32 32 6 [(0xd34d,6)] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 6 1) = true := by decide +kernel
lemma sub_57 : SubRefute 120669 6 1 :=
  prove_submat chk_57 (ball_cons sub_2 (ball_nil)) ok_57
def inpw_58 : List W := mkInpw 162279 12612 [(0x71c7,6)]
abbrev fn_58 (k nu : ℕ) (s : St) : Bool := !noptF 162279 12612 149667 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_58 : checkNode 162279 12612 149667 0x7ffffffff 32 32 6 [(0x71c7,6)] inpw_58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58 : (rs_58).all (fn_58 6 1) = true := by decide +kernel
lemma sub_58 : SubRefute 162279 6 1 :=
  prove_submat chk_58 (ball_cons sub_0 (ball_nil)) ok_58
def inpw_59 : List W := mkInpw 187245 4428 [(0xd34d,6)]
abbrev fn_59 (k nu : ℕ) (s : St) : Bool := !noptF 187245 4428 182817 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_59 : checkNode 187245 4428 182817 0x7ffffffff 32 32 6 [(0xd34d,6)] inpw_59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59 : (rs_59).all (fn_59 6 1) = true := by decide +kernel
lemma sub_59 : SubRefute 187245 6 1 :=
  prove_submat chk_59 (ball_cons sub_2 (ball_nil)) ok_59
def inpw_60 : List W := mkInpw 1864135 12612 [(0x71c7,6)]
abbrev fn_60 (k nu : ℕ) (s : St) : Bool := !noptF 1864135 12612 1851523 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_60 : checkNode 1864135 12612 1851523 0x7ffffffff 32 32 6 [(0x71c7,6)] inpw_60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : (rs_60).all (fn_60 6 1) = true := by decide +kernel
lemma sub_60 : SubRefute 1864135 6 1 :=
  prove_submat chk_60 (ball_cons sub_0 (ball_nil)) ok_60
def inpw_61 : List W := mkInpw 3461965 4428 [(0xd34d,6)]
abbrev fn_61 (k nu : ℕ) (s : St) : Bool := !noptF 3461965 4428 3457537 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_61 : checkNode 3461965 4428 3457537 0x7ffffffff 32 32 6 [(0xd34d,6)] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 6 1) = true := by decide +kernel
lemma sub_61 : SubRefute 3461965 6 1 :=
  prove_submat chk_61 (ball_cons sub_2 (ball_nil)) ok_61
def inpw_62 : List W := mkInpw 5592405 4198724 [(0x540555,6)]
abbrev fn_62 (k nu : ℕ) (s : St) : Bool := !noptF 5592405 4198724 1393681 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_62 : checkNode 5592405 4198724 1393681 0x7ffffffff 32 32 6 [(0x540555,6)] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 6 1) = true := by decide +kernel
lemma sub_62 : SubRefute 5592405 6 1 :=
  prove_submat chk_62 (ball_cons sub_5 (ball_nil)) ok_62
def inpw_63 : List W := mkInpw 5858710 4202756 [(0x596016,5)]
abbrev fn_63 (k nu : ℕ) (s : St) : Bool := !noptF 5858710 4202756 1655954 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 5858710 4202756 1655954 0xffffffff 32 32 5 [(0x596016,5)] inpw_63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : (rs_63).all (fn_63 5 1) = true := by decide +kernel
lemma sub_63 : SubRefute 5858710 5 1 :=
  prove_submat chk_63 (ball_cons sub_8 (ball_nil)) ok_63
def inpw_64 : List W := mkInpw 6124992 4206912 [(0x4d34c0,6)]
abbrev fn_64 (k nu : ℕ) (s : St) : Bool := !noptF 6124992 4206912 1918080 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_64 : checkNode 6124992 4206912 1918080 0x7ffffffff 32 32 6 [(0x4d34c0,6)] inpw_64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : (rs_64).all (fn_64 6 1) = true := by decide +kernel
lemma sub_64 : SubRefute 6124992 6 1 :=
  prove_submat chk_64 (ball_cons sub_4 (ball_nil)) ok_64
def inpw_65 : List W := mkInpw 7604061 4194636 [(0x540555,6)]
abbrev fn_65 (k nu : ℕ) (s : St) : Bool := !noptF 7604061 4194636 3409425 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_65 : checkNode 7604061 4194636 3409425 0x7ffffffff 32 32 6 [(0x540555,6)] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 6 1) = true := by decide +kernel
lemma sub_65 : SubRefute 7604061 6 1 :=
  prove_submat chk_65 (ball_cons sub_5 (ball_nil)) ok_65
def inpw_66 : List W := mkInpw 7720989 4198412 [(0x555015,5)]
abbrev fn_66 (k nu : ℕ) (s : St) : Bool := !noptF 7720989 4198412 3522577 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_66 : List St := (inpw_66.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_66 : checkNode 7720989 4198412 3522577 0xffffffff 32 32 5 [(0x555015,5)] inpw_66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66 : (rs_66).all (fn_66 5 1) = true := by decide +kernel
lemma sub_66 : SubRefute 7720989 5 1 :=
  prove_submat chk_66 (ball_cons sub_6 (ball_nil)) ok_66
def inpw_67 : List W := mkInpw 7987230 4202508 [(0x596016,5)]
abbrev fn_67 (k nu : ℕ) (s : St) : Bool := !noptF 7987230 4202508 3784722 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_67 : List St := (inpw_67.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_67 : checkNode 7987230 4202508 3784722 0xffffffff 32 32 5 [(0x596016,5)] inpw_67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_67 : (rs_67).all (fn_67 5 1) = true := by decide +kernel
lemma sub_67 : SubRefute 7987230 5 1 :=
  prove_submat chk_67 (ball_cons sub_8 (ball_nil)) ok_67
def inpw_68 : List W := mkInpw 9853285 8393028 [(0x940965,6)]
abbrev fn_68 (k nu : ℕ) (s : St) : Bool := !noptF 9853285 8393028 1460257 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_68 : List St := (inpw_68.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_68 : checkNode 9853285 8393028 1460257 0x7ffffffff 32 32 6 [(0x940965,6)] inpw_68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_68 : (rs_68).all (fn_68 6 1) = true := by decide +kernel
lemma sub_68 : SubRefute 9853285 6 1 :=
  prove_submat chk_68 (ball_cons sub_12 (ball_nil)) ok_68
def inpw_69 : List W := mkInpw 10385856 8401216 [(0x8e38c0,6)]
abbrev fn_69 (k nu : ℕ) (s : St) : Bool := !noptF 10385856 8401216 1984640 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_69 : List St := (inpw_69.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_69 : checkNode 10385856 8401216 1984640 0x7ffffffff 32 32 6 [(0x8e38c0,6)] inpw_69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_69 : (rs_69).all (fn_69 6 1) = true := by decide +kernel
lemma sub_69 : SubRefute 10385856 6 1 :=
  prove_submat chk_69 (ball_cons sub_11 (ball_nil)) ok_69
def inpw_70 : List W := mkInpw 11799405 8388940 [(0x940965,6)]
abbrev fn_70 (k nu : ℕ) (s : St) : Bool := !noptF 11799405 8388940 3410465 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_70 : checkNode 11799405 8388940 3410465 0x7ffffffff 32 32 6 [(0x940965,6)] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 6 1) = true := by decide +kernel
lemma sub_70 : SubRefute 11799405 6 1 :=
  prove_submat chk_70 (ball_cons sub_12 (ball_nil)) ok_70
def inpw_71 : List W := mkInpw 11980845 8392716 [(0x965025,5)]
abbrev fn_71 (k nu : ℕ) (s : St) : Bool := !noptF 11980845 8392716 3588129 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_71 : List St := (inpw_71.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_71 : checkNode 11980845 8392716 3588129 0xffffffff 32 32 5 [(0x965025,5)] inpw_71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : (rs_71).all (fn_71 5 1) = true := by decide +kernel
lemma sub_71 : SubRefute 11980845 5 1 :=
  prove_submat chk_71 (ball_cons sub_13 (ball_nil)) ok_71
def inpw_72 : List W := mkInpw 15732540 12583180 [(0x70071c,6)]
abbrev fn_72 (k nu : ℕ) (s : St) : Bool := !noptF 15732540 12583180 3149360 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_72 : checkNode 15732540 12583180 3149360 0x7ffffffff 32 32 6 [(0x70071c,6)] inpw_72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72 : (rs_72).all (fn_72 6 1) = true := by decide +kernel
lemma sub_72 : SubRefute 15732540 6 1 :=
  prove_submat chk_72 (ball_cons sub_10 (ball_nil)) ok_72
def inpw_73 : List W := mkInpw 119304199 83898372 [(0x7007007,6)]
abbrev fn_73 (k nu : ℕ) (s : St) : Bool := !noptF 119304199 83898372 35405827 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_73 : checkNode 119304199 83898372 35405827 0x7ffffffff 32 32 6 [(0x7007007,6)] inpw_73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : (rs_73).all (fn_73 6 1) = true := by decide +kernel
lemma sub_73 : SubRefute 119304199 6 1 :=
  prove_submat chk_73 (ball_cons sub_17 (ball_nil)) ok_73
def inpw_74 : List W := mkInpw 221564941 83890188 [(0xd00d00d,6)]
abbrev fn_74 (k nu : ℕ) (s : St) : Bool := !noptF 221564941 83890188 137674753 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_74 : List St := (inpw_74.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_74 : checkNode 221564941 83890188 137674753 0x7ffffffff 32 32 6 [(0xd00d00d,6)] inpw_74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_74 : (rs_74).all (fn_74 6 1) = true := by decide +kernel
lemma sub_74 : SubRefute 221564941 6 1 :=
  prove_submat chk_74 (ball_cons sub_19 (ball_nil)) ok_74
def inpw_75 : List W := mkInpw 251719695 83898380 [(0x7007007,6),(0xb00b00b,6),(0xd00d00d,6),(0xe00e00e,6)]
abbrev fn_75 (k nu : ℕ) (s : St) : Bool := !noptF 251719695 83898380 167821315 0xfffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_75 : List St := (inpw_75.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_75 : checkNode 251719695 83898380 167821315 0xfffffffff 8521760 8788065 7 [(0x7007007,6),(0xb00b00b,6),(0xd00d00d,6),(0xe00e00e,6)] inpw_75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_75 : (rs_75).all (fn_75 7 1) = true := by decide +kernel
lemma sub_75 : SubRefute 251719695 7 1 :=
  prove_submat chk_75 (ball_cons sub_17 (ball_cons sub_18 (ball_cons sub_19 (ball_cons sub_20 (ball_nil))))) ok_75
def inpw_76 : List W := mkInpw 323825683 289419264 [(0x134d3000,6)]
abbrev fn_76 (k nu : ℕ) (s : St) : Bool := !noptF 323825683 289419264 34406419 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_76 : List St := (inpw_76.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_76 : checkNode 323825683 289419264 34406419 0x7ffffffff 32 32 6 [(0x134d3000,6)] inpw_76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_76 : (rs_76).all (fn_76 6 1) = true := by decide +kernel
lemma sub_76 : SubRefute 323825683 6 1 :=
  prove_submat chk_76 (ball_cons sub_21 (ball_nil)) ok_76
def inpw_77 : List W := mkInpw 323826880 289419328 [(0x4d34c0,6)]
abbrev fn_77 (k nu : ℕ) (s : St) : Bool := !noptF 323826880 289419328 34407552 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_77 : List St := (inpw_77.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_77 : checkNode 323826880 289419328 34407552 0xfffffffff 32 32 6 [(0x4d34c0,6)] inpw_77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_77 : (rs_77).all (fn_77 6 1) = true := by decide +kernel
lemma sub_77 : SubRefute 323826880 6 1 :=
  prove_submat chk_77 (ball_cons sub_4 (ball_nil)) ok_77
def inpw_78 : List W := mkInpw 357913920 356520256 [(0x555540,6)]
abbrev fn_78 (k nu : ℕ) (s : St) : Bool := !noptF 357913920 356520256 1393664 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_78 : List St := (inpw_78.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_78 : checkNode 357913920 356520256 1393664 0x7ffffffff 32 32 6 [(0x555540,6)] inpw_78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_78 : (rs_78).all (fn_78 6 1) = true := by decide +kernel
lemma sub_78 : SubRefute 357913920 6 1 :=
  prove_submat chk_78 (ball_cons sub_7 (ball_nil)) ok_78
def inpw_79 : List W := mkInpw 374956054 339746820 [(0x16016016,6)]
abbrev fn_79 (k nu : ℕ) (s : St) : Bool := !noptF 374956054 339746820 35209234 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_79 : List St := (inpw_79.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_79 : checkNode 374956054 339746820 35209234 0x7ffffffff 32 32 6 [(0x16016016,6)] inpw_79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79 : (rs_79).all (fn_79 6 1) = true := by decide +kernel
lemma sub_79 : SubRefute 374956054 6 1 :=
  prove_submat chk_79 (ball_cons sub_22 (ball_nil)) ok_79
def inpw_80 : List W := mkInpw 385970199 352333828 [(0x7007007,6)]
abbrev fn_80 (k nu : ℕ) (s : St) : Bool := !noptF 385970199 352333828 33636371 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_80 : List St := (inpw_80.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_80 : checkNode 385970199 352333828 33636371 0xfffffffff 32 32 6 [(0x7007007,6)] inpw_80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : (rs_80).all (fn_80 6 1) = true := by decide +kernel
lemma sub_80 : SubRefute 385970199 6 1 :=
  prove_submat chk_80 (ball_cons sub_17 (ball_nil)) ok_80
def inpw_81 : List W := mkInpw 385971648 352334144 [(0x16016580,6)]
abbrev fn_81 (k nu : ℕ) (s : St) : Bool := !noptF 385971648 352334144 33637504 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_81 : checkNode 385971648 352334144 33637504 0x7ffffffff 32 32 6 [(0x16016580,6)] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 6 1) = true := by decide +kernel
lemma sub_81 : SubRefute 385971648 6 1 :=
  prove_submat chk_81 (ball_cons sub_23 (ball_nil)) ok_81
def inpw_82 : List W := mkInpw 391999488 356528128 [(0x134d3000,6)]
abbrev fn_82 (k nu : ℕ) (s : St) : Bool := !noptF 391999488 356528128 35471360 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_82 : List St := (inpw_82.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_82 : checkNode 391999488 356528128 35471360 0xfffffffff 32 32 6 [(0x134d3000,6)] inpw_82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82 : (rs_82).all (fn_82 6 1) = true := by decide +kernel
lemma sub_82 : SubRefute 391999488 6 1 :=
  prove_submat chk_82 (ball_cons sub_21 (ball_nil)) ok_82
def inpw_83 : List W := mkInpw 426086425 289411080 [(0x19019019,6)]
abbrev fn_83 (k nu : ℕ) (s : St) : Bool := !noptF 426086425 289411080 136675345 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_83 : List St := (inpw_83.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_83 : checkNode 426086425 289411080 136675345 0x7ffffffff 32 32 6 [(0x19019019,6)] inpw_83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_83 : (rs_83).all (fn_83 6 1) = true := by decide +kernel
lemma sub_83 : SubRefute 426086425 6 1 :=
  prove_submat chk_83 (ball_cons sub_25 (ball_nil)) ok_83
def inpw_84 : List W := mkInpw 453095451 285224968 [(0xb00b00b,6)]
abbrev fn_84 (k nu : ℕ) (s : St) : Bool := !noptF 453095451 285224968 167870483 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 453095451 285224968 167870483 0x7ffffffff 32 32 6 [(0xb00b00b,6)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 6 1) = true := by decide +kernel
lemma sub_84 : SubRefute 453095451 6 1 :=
  prove_submat chk_84 (ball_cons sub_18 (ball_nil)) ok_84
def inpw_85 : List W := mkInpw 460173312 289419264 [(0x134d3000,6)]
abbrev fn_85 (k nu : ℕ) (s : St) : Bool := !noptF 460173312 289419264 170754048 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_85 : List St := (inpw_85.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_85 : checkNode 460173312 289419264 170754048 0x7ffffffff 32 32 6 [(0x134d3000,6)] inpw_85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : (rs_85).all (fn_85 6 1) = true := by decide +kernel
lemma sub_85 : SubRefute 460173312 6 1 :=
  prove_submat chk_85 (ball_cons sub_21 (ball_nil)) ok_85
def inpw_86 : List W := mkInpw 477103900 339738892 [(0x70071c,6)]
abbrev fn_86 (k nu : ℕ) (s : St) : Bool := !noptF 477103900 339738892 137365008 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_86 : List St := (inpw_86.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_86 : checkNode 477103900 339738892 137365008 0xfffffffff 32 32 6 [(0x70071c,6)] inpw_86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_86 : (rs_86).all (fn_86 6 1) = true := by decide +kernel
lemma sub_86 : SubRefute 477103900 6 1 :=
  prove_submat chk_86 (ball_cons sub_10 (ball_nil)) ok_86
def inpw_87 : List W := mkInpw 477216796 339738636 [(0x1c70001c,6)]
abbrev fn_87 (k nu : ℕ) (s : St) : Bool := !noptF 477216796 339738636 137478160 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_87 : checkNode 477216796 339738636 137478160 0x7ffffffff 32 32 6 [(0x1c70001c,6)] inpw_87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : (rs_87).all (fn_87 6 1) = true := by decide +kernel
lemma sub_87 : SubRefute 477216796 6 1 :=
  prove_submat chk_87 (ball_cons sub_27 (ball_nil)) ok_87
def inpw_88 : List W := mkInpw 486541149 352321868 [(0x19000659,6)]
abbrev fn_88 (k nu : ℕ) (s : St) : Bool := !noptF 486541149 352321868 134219281 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_88 : List St := (inpw_88.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_88 : checkNode 486541149 352321868 134219281 0x7ffffffff 32 32 6 [(0x19000659,6)] inpw_88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : (rs_88).all (fn_88 6 1) = true := by decide +kernel
lemma sub_88 : SubRefute 486541149 6 1 :=
  prove_submat chk_88 (ball_cons sub_24 (ball_nil)) ok_88
def inpw_89 : List W := mkInpw 486658077 352325644 [(0xd00d00d,6)]
abbrev fn_89 (k nu : ℕ) (s : St) : Bool := !noptF 486658077 352325644 134332433 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 486658077 352325644 134332433 0xfffffffff 32 32 6 [(0xd00d00d,6)] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : (rs_89).all (fn_89 6 1) = true := by decide +kernel
lemma sub_89 : SubRefute 486658077 6 1 :=
  prove_submat chk_89 (ball_cons sub_19 (ball_nil)) ok_89
def inpw_90 : List W := mkInpw 494141469 356515852 [(0x19640019,6)]
abbrev fn_90 (k nu : ℕ) (s : St) : Bool := !noptF 494141469 356515852 137625617 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_90 : checkNode 494141469 356515852 137625617 0xfffffffff 32 32 6 [(0x19640019,6)] inpw_90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_90 : (rs_90).all (fn_90 6 1) = true := by decide +kernel
lemma sub_90 : SubRefute 494141469 6 1 :=
  prove_submat chk_90 (ball_cons sub_26 (ball_nil)) ok_90
def inpw_91 : List W := mkInpw 503439390 335552524 [(0xe00e00e,6)]
abbrev fn_91 (k nu : ℕ) (s : St) : Bool := !noptF 503439390 335552524 167886866 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_91 : List St := (inpw_91.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_91 : checkNode 503439390 335552524 167886866 0x7ffffffff 32 32 6 [(0xe00e00e,6)] inpw_91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_91 : (rs_91).all (fn_91 6 1) = true := by decide +kernel
lemma sub_91 : SubRefute 503439390 6 1 :=
  prove_submat chk_91 (ball_cons sub_20 (ball_nil)) ok_91
def inpw_92 : List W := mkInpw 511180830 339738636 [(0x1c70001c,6)]
abbrev fn_92 (k nu : ℕ) (s : St) : Bool := !noptF 511180830 339738636 171442194 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_92 : checkNode 511180830 339738636 171442194 0x7ffffffff 32 32 6 [(0x1c70001c,6)] inpw_92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92 : (rs_92).all (fn_92 6 1) = true := by decide +kernel
lemma sub_92 : SubRefute 511180830 6 1 :=
  prove_submat chk_92 (ball_cons sub_27 (ball_nil)) ok_92
def inpw_93 : List W := mkInpw 596520995 562049024 [(0x238e3000,6)]
abbrev fn_93 (k nu : ℕ) (s : St) : Bool := !noptF 596520995 562049024 34471971 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_93 : checkNode 596520995 562049024 34471971 0x7ffffffff 32 32 6 [(0x238e3000,6)] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93 : (rs_93).all (fn_93 6 1) = true := by decide +kernel
lemma sub_93 : SubRefute 596520995 6 1 :=
  prove_submat chk_93 (ball_cons sub_28 (ball_nil)) ok_93
def inpw_94 : List W := mkInpw 596523200 562049088 [(0x8e38c0,6)]
abbrev fn_94 (k nu : ℕ) (s : St) : Bool := !noptF 596523200 562049088 34474112 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_94 : checkNode 596523200 562049088 34474112 0xfffffffff 32 32 6 [(0x8e38c0,6)] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : (rs_94).all (fn_94 6 1) = true := by decide +kernel
lemma sub_94 : SubRefute 596523200 6 1 :=
  prove_submat chk_94 (ball_cons sub_11 (ball_nil)) ok_94
def inpw_95 : List W := mkInpw 630610240 629150016 [(0x965940,6)]
abbrev fn_95 (k nu : ℕ) (s : St) : Bool := !noptF 630610240 629150016 1460224 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_95 : checkNode 630610240 629150016 1460224 0x7ffffffff 32 32 6 [(0x965940,6)] inpw_95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_95 : (rs_95).all (fn_95 6 1) = true := by decide +kernel
lemma sub_95 : SubRefute 630610240 6 1 :=
  prove_submat chk_95 (ball_cons sub_14 (ball_nil)) ok_95
def inpw_96 : List W := mkInpw 647651366 612376580 [(0x26026026,6)]
abbrev fn_96 (k nu : ℕ) (s : St) : Bool := !noptF 647651366 612376580 35274786 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_96 : checkNode 647651366 612376580 35274786 0x7ffffffff 32 32 6 [(0x26026026,6)] inpw_96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : (rs_96).all (fn_96 6 1) = true := by decide +kernel
lemma sub_96 : SubRefute 647651366 6 1 :=
  prove_submat chk_96 (ball_cons sub_29 (ball_nil)) ok_96
def inpw_97 : List W := mkInpw 654471207 620769284 [(0x7007007,6)]
abbrev fn_97 (k nu : ℕ) (s : St) : Bool := !noptF 654471207 620769284 33701923 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 654471207 620769284 33701923 0xfffffffff 32 32 6 [(0x7007007,6)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 6 1) = true := by decide +kernel
lemma sub_97 : SubRefute 654471207 6 1 :=
  prove_submat chk_97 (ball_cons sub_17 (ball_nil)) ok_97
def inpw_98 : List W := mkInpw 654473664 620769600 [(0x26026980,6)]
abbrev fn_98 (k nu : ℕ) (s : St) : Bool := !noptF 654473664 620769600 33704064 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_98 : checkNode 654473664 620769600 33704064 0x7ffffffff 32 32 6 [(0x26026980,6)] inpw_98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : (rs_98).all (fn_98 6 1) = true := by decide +kernel
lemma sub_98 : SubRefute 654473664 6 1 :=
  prove_submat chk_98 (ball_cons sub_30 (ball_nil)) ok_98
def inpw_99 : List W := mkInpw 664694784 629157888 [(0x238e3000,6)]
abbrev fn_99 (k nu : ℕ) (s : St) : Bool := !noptF 664694784 629157888 35536896 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_99 : checkNode 664694784 629157888 35536896 0xfffffffff 32 32 6 [(0x238e3000,6)] inpw_99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : (rs_99).all (fn_99 6 1) = true := by decide +kernel
lemma sub_99 : SubRefute 664694784 6 1 :=
  prove_submat chk_99 (ball_cons sub_28 (ball_nil)) ok_99
def inpw_100 : List W := mkInpw 698781737 562040840 [(0x29029029,6)]
abbrev fn_100 (k nu : ℕ) (s : St) : Bool := !noptF 698781737 562040840 136740897 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 698781737 562040840 136740897 0x7ffffffff 32 32 6 [(0x29029029,6)] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : (rs_100).all (fn_100 6 1) = true := by decide +kernel
lemma sub_100 : SubRefute 698781737 6 1 :=
  prove_submat chk_100 (ball_cons sub_32 (ball_nil)) ok_100
def inpw_101 : List W := mkInpw 721596459 553660424 [(0xb00b00b,6)]
abbrev fn_101 (k nu : ℕ) (s : St) : Bool := !noptF 721596459 553660424 167936035 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_101 : checkNode 721596459 553660424 167936035 0x7ffffffff 32 32 6 [(0xb00b00b,6)] inpw_101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_101 : (rs_101).all (fn_101 6 1) = true := by decide +kernel
lemma sub_101 : SubRefute 721596459 6 1 :=
  prove_submat chk_101 (ball_cons sub_18 (ball_nil)) ok_101
def inpw_102 : List W := mkInpw 732868608 562049024 [(0x238e3000,6)]
abbrev fn_102 (k nu : ℕ) (s : St) : Bool := !noptF 732868608 562049024 170819584 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_102 : checkNode 732868608 562049024 170819584 0x7ffffffff 32 32 6 [(0x238e3000,6)] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : (rs_102).all (fn_102 6 1) = true := by decide +kernel
lemma sub_102 : SubRefute 732868608 6 1 :=
  prove_submat chk_102 (ball_cons sub_28 (ball_nil)) ok_102
def inpw_103 : List W := mkInpw 749912108 612368396 [(0x2cb0002c,6)]
abbrev fn_103 (k nu : ℕ) (s : St) : Bool := !noptF 749912108 612368396 137543712 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 749912108 612368396 137543712 0x7ffffffff 32 32 6 [(0x2cb0002c,6)] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 6 1) = true := by decide +kernel
lemma sub_103 : SubRefute 749912108 6 1 :=
  prove_submat chk_103 (ball_cons sub_34 (ball_nil)) ok_103
def inpw_104 : List W := mkInpw 754977645 620757324 [(0x29000a69,6)]
abbrev fn_104 (k nu : ℕ) (s : St) : Bool := !noptF 754977645 620757324 134220321 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_104 : List St := (inpw_104.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_104 : checkNode 754977645 620757324 134220321 0x7ffffffff 32 32 6 [(0x29000a69,6)] inpw_104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_104 : (rs_104).all (fn_104 6 1) = true := by decide +kernel
lemma sub_104 : SubRefute 754977645 6 1 :=
  prove_submat chk_104 (ball_cons sub_31 (ball_nil)) ok_104
def inpw_105 : List W := mkInpw 755159085 620761100 [(0xd00d00d,6)]
abbrev fn_105 (k nu : ℕ) (s : St) : Bool := !noptF 755159085 620761100 134397985 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_105 : List St := (inpw_105.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_105 : checkNode 755159085 620761100 134397985 0xfffffffff 32 32 6 [(0xd00d00d,6)] inpw_105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_105 : (rs_105).all (fn_105 6 1) = true := by decide +kernel
lemma sub_105 : SubRefute 755159085 6 1 :=
  prove_submat chk_105 (ball_cons sub_19 (ball_nil)) ok_105
def inpw_106 : List W := mkInpw 766771245 629145612 [(0x29a40029,6)]
abbrev fn_106 (k nu : ℕ) (s : St) : Bool := !noptF 766771245 629145612 137625633 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_106 : List St := (inpw_106.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_106 : checkNode 766771245 629145612 137625633 0xfffffffff 32 32 6 [(0x29a40029,6)] inpw_106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_106 : (rs_106).all (fn_106 6 1) = true := by decide +kernel
lemma sub_106 : SubRefute 766771245 6 1 :=
  prove_submat chk_106 (ball_cons sub_33 (ball_nil)) ok_106
def inpw_107 : List W := mkInpw 771940398 603987980 [(0xe00e00e,6)]
abbrev fn_107 (k nu : ℕ) (s : St) : Bool := !noptF 771940398 603987980 167952418 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_107 : List St := (inpw_107.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_107 : checkNode 771940398 603987980 167952418 0x7ffffffff 32 32 6 [(0xe00e00e,6)] inpw_107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_107 : (rs_107).all (fn_107 6 1) = true := by decide +kernel
lemma sub_107 : SubRefute 771940398 6 1 :=
  prove_submat chk_107 (ball_cons sub_20 (ball_nil)) ok_107
def inpw_108 : List W := mkInpw 783810606 612368396 [(0x2cb0002c,6)]
abbrev fn_108 (k nu : ℕ) (s : St) : Bool := !noptF 783810606 612368396 171442210 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_108 : List St := (inpw_108.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_108 : checkNode 783810606 612368396 171442210 0x7ffffffff 32 32 6 [(0x2cb0002c,6)] inpw_108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_108 : (rs_108).all (fn_108 6 1) = true := by decide +kernel
lemma sub_108 : SubRefute 783810606 6 1 :=
  prove_submat chk_108 (ball_cons sub_34 (ball_nil)) ok_108
def inpw_109 : List W := mkInpw 13958697805 8589939020 [(0xd34d,6),(0x34000034d,6),(0x34000d00d,6),(0x34000d340,6)]
abbrev fn_109 (k nu : ℕ) (s : St) : Bool := !noptF 13958697805 8589939020 5368758785 0xfffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_109 : List St := (inpw_109.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_109 : checkNode 13958697805 8589939020 5368758785 0xfffffffff 8521760 8788065 7 [(0xd34d,6),(0x34000034d,6),(0x34000d00d,6),(0x34000d340,6)] inpw_109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_109 : (rs_109).all (fn_109 7 1) = true := by decide +kernel
lemma sub_109 : SubRefute 13958697805 7 1 :=
  prove_submat chk_109 (ball_cons sub_2 (ball_cons sub_37 (ball_cons sub_38 (ball_cons sub_39 (ball_nil))))) ok_109
def inpw_110 : List W := mkInpw 13962052429 8589934924 [(0x34000034d,6)]
abbrev fn_110 (k nu : ℕ) (s : St) : Bool := !noptF 13962052429 8589934924 5372117505 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_110 : checkNode 13962052429 8589934924 5372117505 0x7ffffffff 32 32 6 [(0x34000034d,6)] inpw_110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_110 : (rs_110).all (fn_110 6 1) = true := by decide +kernel
lemma sub_110 : SubRefute 13962052429 6 1 :=
  prove_submat chk_110 (ball_cons sub_37 (ball_nil)) ok_110
def inpw_111 : List W := mkInpw 14176748365 8673821004 [(0x34000034d,6)]
abbrev fn_111 (k nu : ℕ) (s : St) : Bool := !noptF 14176748365 8673821004 5502927361 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_111 : List St := (inpw_111.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_111 : checkNode 14176748365 8673821004 5502927361 0x7ffffffff 32 32 6 [(0x34000034d,6)] inpw_111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_111 : (rs_111).all (fn_111 6 1) = true := by decide +kernel
lemma sub_111 : SubRefute 14176748365 6 1 :=
  prove_submat chk_111 (ball_cons sub_37 (ball_nil)) ok_111
def inpw_112 : List W := mkInpw 14176800781 8673824780 [(0xd00d00d,6),(0x34000d00d,6),(0x34d00000d,6),(0x34d00d000,6)]
abbrev fn_112 (k nu : ℕ) (s : St) : Bool := !noptF 14176800781 8673824780 5502976001 0xfffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_112 : List St := (inpw_112.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_112 : checkNode 14176800781 8673824780 5502976001 0xfffffffff 8521760 8788065 7 [(0xd00d00d,6),(0x34000d00d,6),(0x34d00000d,6),(0x34d00d000,6)] inpw_112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_112 : (rs_112).all (fn_112 7 1) = true := by decide +kernel
lemma sub_112 : SubRefute 14176800781 7 1 :=
  prove_submat chk_112 (ball_cons sub_19 (ball_cons sub_38 (ball_cons sub_40 (ball_cons sub_41 (ball_nil))))) ok_112
def inpw_113 : List W := mkInpw 14180155405 8673820684 [(0x34d00000d,6)]
abbrev fn_113 (k nu : ℕ) (s : St) : Bool := !noptF 14180155405 8673820684 5506334721 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_113 : List St := (inpw_113.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_113 : checkNode 14180155405 8673820684 5506334721 0x7ffffffff 32 32 6 [(0x34d00000d,6)] inpw_113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_113 : (rs_113).all (fn_113 6 1) = true := by decide +kernel
lemma sub_113 : SubRefute 14180155405 6 1 :=
  prove_submat chk_113 (ball_cons sub_40 (ball_nil)) ok_113
def inpw_114 : List W := mkInpw 15267323918 8657051660 [(0xe00e00e,6)]
abbrev fn_114 (k nu : ℕ) (s : St) : Bool := !noptF 15267323918 8657051660 6610272258 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_114 : checkNode 15267323918 8657051660 6610272258 0x7ffffffff 32 32 6 [(0xe00e00e,6)] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 6 1) = true := by decide +kernel
lemma sub_114 : SubRefute 15267323918 6 1 :=
  prove_submat chk_114 (ball_cons sub_20 (ball_nil)) ok_114
def inpw_115 : List W := mkInpw 15267324800 8657051904 [(0x38000e380,5)]
abbrev fn_115 (k nu : ℕ) (s : St) : Bool := !noptF 15267324800 8657051904 6610272896 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_115 : List St := (inpw_115.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_115 : checkNode 15267324800 8657051904 6610272896 0xffffffff 32 32 5 [(0x38000e380,5)] inpw_115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_115 : (rs_115).all (fn_115 5 1) = true := by decide +kernel
lemma sub_115 : SubRefute 15267324800 5 1 :=
  prove_submat chk_115 (ball_cons sub_42 (ball_nil)) ok_115
def inpw_116 : List W := mkInpw 20724920320 289419264 [(0x134d3000,6)]
abbrev fn_116 (k nu : ℕ) (s : St) : Bool := !noptF 20724920320 289419264 20435501056 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_116 : List St := (inpw_116.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_116 : checkNode 20724920320 289419264 20435501056 0x7ffffffff 32 32 6 [(0x134d3000,6)] inpw_116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_116 : (rs_116).all (fn_116 6 1) = true := by decide +kernel
lemma sub_116 : SubRefute 20724920320 6 1 :=
  prove_submat chk_116 (ball_cons sub_21 (ball_nil)) ok_116
def inpw_117 : List W := mkInpw 26850201625 8594133000 [(0x659019,5)]
abbrev fn_117 (k nu : ℕ) (s : St) : Bool := !noptF 26850201625 8594133000 18256068625 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_117 : checkNode 26850201625 8594133000 18256068625 0xffffffff 32 32 5 [(0x659019,5)] inpw_117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117 : (rs_117).all (fn_117 5 1) = true := by decide +kernel
lemma sub_117 : SubRefute 26850201625 5 1 :=
  prove_submat chk_117 (ball_cons sub_9 (ball_nil)) ok_117
def inpw_118 : List W := mkInpw 26850203200 8594133056 [(0x640640640,5)]
abbrev fn_118 (k nu : ℕ) (s : St) : Bool := !noptF 26850203200 8594133056 18256070144 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_118 : checkNode 26850203200 8594133056 18256070144 0xffffffff 32 32 5 [(0x640640640,5)] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 5 1) = true := by decide +kernel
lemma sub_118 : SubRefute 26850203200 5 1 :=
  prove_submat chk_118 (ball_cons sub_44 (ball_nil)) ok_118
def inpw_119 : List W := mkInpw 27262977625 8875147336 [(0x19000659,6)]
abbrev fn_119 (k nu : ℕ) (s : St) : Bool := !noptF 27262977625 8875147336 18387830289 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_119 : List St := (inpw_119.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_119 : checkNode 27262977625 8875147336 18387830289 0x7ffffffff 32 32 6 [(0x19000659,6)] inpw_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_119 : (rs_119).all (fn_119 6 1) = true := by decide +kernel
lemma sub_119 : SubRefute 27262977625 6 1 :=
  prove_submat chk_119 (ball_cons sub_24 (ball_nil)) ok_119
def inpw_120 : List W := mkInpw 27263078425 8875151368 [(0x19019019,6)]
abbrev fn_120 (k nu : ℕ) (s : St) : Bool := !noptF 27263078425 8875151368 18387927057 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_120 : List St := (inpw_120.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_120 : checkNode 27263078425 8875151368 18387927057 0x7ffffffff 32 32 6 [(0x19019019,6)] inpw_120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_120 : (rs_120).all (fn_120 6 1) = true := by decide +kernel
lemma sub_120 : SubRefute 27263078425 6 1 :=
  prove_submat chk_120 (ball_cons sub_25 (ball_nil)) ok_120
def inpw_121 : List W := mkInpw 27269529625 8879341576 [(0x19640019,6)]
abbrev fn_121 (k nu : ℕ) (s : St) : Bool := !noptF 27269529625 8879341576 18390188049 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_121 : List St := (inpw_121.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_121 : checkNode 27269529625 8879341576 18390188049 0x7ffffffff 32 32 6 [(0x19640019,6)] inpw_121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_121 : (rs_121).all (fn_121 6 1) = true := by decide +kernel
lemma sub_121 : SubRefute 27269529625 6 1 :=
  prove_submat chk_121 (ball_cons sub_26 (ball_nil)) ok_121
def inpw_122 : List W := mkInpw 27269632000 8879345664 [(0x659019000,6)]
abbrev fn_122 (k nu : ℕ) (s : St) : Bool := !noptF 27269632000 8879345664 18390286336 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_122 : List St := (inpw_122.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_122 : checkNode 27269632000 8879345664 18390286336 0x7ffffffff 32 32 6 [(0x659019000,6)] inpw_122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_122 : (rs_122).all (fn_122 6 1) = true := by decide +kernel
lemma sub_122 : SubRefute 27269632000 6 1 :=
  prove_submat chk_122 (ball_cons sub_46 (ball_nil)) ok_122
def inpw_123 : List W := mkInpw 28998217728 8594141184 [(0x640659000,5)]
abbrev fn_123 (k nu : ℕ) (s : St) : Bool := !noptF 28998217728 8594141184 20404076544 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_123 : List St := (inpw_123.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_123 : checkNode 28998217728 8594141184 20404076544 0xffffffff 32 32 5 [(0x640659000,5)] inpw_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_123 : (rs_123).all (fn_123 5 1) = true := by decide +kernel
lemma sub_123 : SubRefute 28998217728 5 1 :=
  prove_submat chk_123 (ball_cons sub_45 (ball_nil)) ok_123
def inpw_124 : List W := mkInpw 29444124672 8875159552 [(0x2cb00b000,6)]
abbrev fn_124 (k nu : ℕ) (s : St) : Bool := !noptF 29444124672 8875159552 20568965120 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_124 : List St := (inpw_124.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_124 : checkNode 29444124672 8875159552 20568965120 0x7ffffffff 32 32 6 [(0x2cb00b000,6)] inpw_124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_124 : (rs_124).all (fn_124 6 1) = true := by decide +kernel
lemma sub_124 : SubRefute 29444124672 6 1 :=
  prove_submat chk_124 (ball_cons sub_36 (ball_nil)) ok_124
def inpw_125 : List W := mkInpw 30072112924 8594129164 [(0x70071c,6)]
abbrev fn_125 (k nu : ℕ) (s : St) : Bool := !noptF 30072112924 8594129164 21477983760 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_125 : List St := (inpw_125.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_125 : checkNode 30072112924 8594129164 21477983760 0x7ffffffff 32 32 6 [(0x70071c,6)] inpw_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_125 : (rs_125).all (fn_125 6 1) = true := by decide +kernel
lemma sub_125 : SubRefute 30072112924 6 1 :=
  prove_submat chk_125 (ball_cons sub_10 (ball_nil)) ok_125
def inpw_126 : List W := mkInpw 30534534940 8925479180 [(0x71c00001c,6)]
abbrev fn_126 (k nu : ℕ) (s : St) : Bool := !noptF 30534534940 8925479180 21609055760 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_126 : List St := (inpw_126.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_126 : checkNode 30534534940 8925479180 21609055760 0xfffffffff 32 32 6 [(0x71c00001c,6)] inpw_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126 : (rs_126).all (fn_126 6 1) = true := by decide +kernel
lemma sub_126 : SubRefute 30534534940 6 1 :=
  prove_submat chk_126 (ball_cons sub_48 (ball_nil)) ok_126
def inpw_127 : List W := mkInpw 30534647836 8925478924 [(0x71c00001c,6)]
abbrev fn_127 (k nu : ℕ) (s : St) : Bool := !noptF 30534647836 8925478924 21609168912 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_127 : List St := (inpw_127.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_127 : checkNode 30534647836 8925478924 21609168912 0x7ffffffff 32 32 6 [(0x71c00001c,6)] inpw_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_127 : (rs_127).all (fn_127 6 1) = true := by decide +kernel
lemma sub_127 : SubRefute 30534647836 6 1 :=
  prove_submat chk_127 (ball_cons sub_48 (ball_nil)) ok_127
def inpw_128 : List W := mkInpw 30541873180 8929673228 [(0x1c70001c,6),(0x70070001c,6),(0x71c00001c,6),(0x71c700000,6)]
abbrev fn_128 (k nu : ℕ) (s : St) : Bool := !noptF 30541873180 8929673228 21612199952 0xfffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_128 : List St := (inpw_128.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_128 : checkNode 30541873180 8929673228 21612199952 0xfffffffff 8521760 8788065 7 [(0x1c70001c,6),(0x70070001c,6),(0x71c00001c,6),(0x71c700000,6)] inpw_128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_128 : (rs_128).all (fn_128 7 1) = true := by decide +kernel
lemma sub_128 : SubRefute 30541873180 7 1 :=
  prove_submat chk_128 (ball_cons sub_27 (ball_cons sub_47 (ball_cons sub_48 (ball_cons sub_50 (ball_nil))))) ok_128
def inpw_129 : List W := mkInpw 31138514781 8589934924 [(0x34000034d,6)]
abbrev fn_129 (k nu : ℕ) (s : St) : Bool := !noptF 31138514781 8589934924 22548579857 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_129 : List St := (inpw_129.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_129 : checkNode 31138514781 8589934924 22548579857 0x7ffffffff 32 32 6 [(0x34000034d,6)] inpw_129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_129 : (rs_129).all (fn_129 6 1) = true := by decide +kernel
lemma sub_129 : SubRefute 31138514781 6 1 :=
  prove_submat chk_129 (ball_cons sub_37 (ball_nil)) ok_129
def inpw_130 : List W := mkInpw 32715571230 8925478924 [(0x71c00001c,6)]
abbrev fn_130 (k nu : ℕ) (s : St) : Bool := !noptF 32715571230 8925478924 23790092306 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_130 : List St := (inpw_130.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_130 : checkNode 32715571230 8925478924 23790092306 0x7ffffffff 32 32 6 [(0x71c00001c,6)] inpw_130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_130 : (rs_130).all (fn_130 6 1) = true := by decide +kernel
lemma sub_130 : SubRefute 32715571230 6 1 :=
  prove_submat chk_130 (ball_cons sub_48 (ball_nil)) ok_130
def inpw_131 : List W := mkInpw 32715694080 8925487104 [(0x38e00e000,5)]
abbrev fn_131 (k nu : ℕ) (s : St) : Bool := !noptF 32715694080 8925487104 23790206976 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_131 : List St := (inpw_131.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_131 : checkNode 32715694080 8925487104 23790206976 0xffffffff 32 32 5 [(0x38e00e000,5)] inpw_131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_131 : (rs_131).all (fn_131 5 1) = true := by decide +kernel
lemma sub_131 : SubRefute 32715694080 5 1 :=
  prove_submat chk_131 (ball_cons sub_43 (ball_nil)) ok_131
def inpw_132 : List W := mkInpw 38177484800 562049024 [(0x238e3000,6)]
abbrev fn_132 (k nu : ℕ) (s : St) : Bool := !noptF 38177484800 562049024 37615435776 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_132 : List St := (inpw_132.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_132 : checkNode 38177484800 562049024 37615435776 0x7ffffffff 32 32 6 [(0x238e3000,6)] inpw_132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_132 : (rs_132).all (fn_132 6 1) = true := by decide +kernel
lemma sub_132 : SubRefute 38177484800 6 1 :=
  prove_submat chk_132 (ball_cons sub_28 (ball_nil)) ok_132
def inpw_133 : List W := mkInpw 44034330665 8598327304 [(0xa69029,5)]
abbrev fn_133 (k nu : ℕ) (s : St) : Bool := !noptF 44034330665 8598327304 35436003361 0xffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_133 : List St := (inpw_133.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_133 : checkNode 44034330665 8598327304 35436003361 0xffffffff 32 32 5 [(0xa69029,5)] inpw_133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133 : (rs_133).all (fn_133 5 1) = true := by decide +kernel
lemma sub_133 : SubRefute 44034330665 5 1 :=
  prove_submat chk_133 (ball_cons sub_15 (ball_nil)) ok_133
def inpw_134 : List W := mkInpw 44711283305 9143582792 [(0x29000a69,6)]
abbrev fn_134 (k nu : ℕ) (s : St) : Bool := !noptF 44711283305 9143582792 35567700513 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_134 : List St := (inpw_134.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_134 : checkNode 44711283305 9143582792 35567700513 0x7ffffffff 32 32 6 [(0x29000a69,6)] inpw_134 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_134 : (rs_134).all (fn_134 6 1) = true := by decide +kernel
lemma sub_134 : SubRefute 44711283305 6 1 :=
  prove_submat chk_134 (ball_cons sub_31 (ball_nil)) ok_134
def inpw_135 : List W := mkInpw 44711448617 9143586824 [(0x29029029,6)]
abbrev fn_135 (k nu : ℕ) (s : St) : Bool := !noptF 44711448617 9143586824 35567861793 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_135 : List St := (inpw_135.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_135 : checkNode 44711448617 9143586824 35567861793 0x7ffffffff 32 32 6 [(0x29029029,6)] inpw_135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_135 : (rs_135).all (fn_135 6 1) = true := by decide +kernel
lemma sub_135 : SubRefute 44711448617 6 1 :=
  prove_submat chk_135 (ball_cons sub_32 (ball_nil)) ok_135
def inpw_136 : List W := mkInpw 44722028585 9151971336 [(0x29a40029,6)]
abbrev fn_136 (k nu : ℕ) (s : St) : Bool := !noptF 44722028585 9151971336 35570057249 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_136 : List St := (inpw_136.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_136 : checkNode 44722028585 9151971336 35570057249 0x7ffffffff 32 32 6 [(0x29a40029,6)] inpw_136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_136 : (rs_136).all (fn_136 6 1) = true := by decide +kernel
lemma sub_136 : SubRefute 44722028585 6 1 :=
  prove_submat chk_136 (ball_cons sub_33 (ball_nil)) ok_136
def inpw_137 : List W := mkInpw 44722196480 9151975424 [(0xa69029000,6)]
abbrev fn_137 (k nu : ℕ) (s : St) : Bool := !noptF 44722196480 9151975424 35570221056 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_137 : List St := (inpw_137.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_137 : checkNode 44722196480 9151975424 35570221056 0x7ffffffff 32 32 6 [(0xa69029000,6)] inpw_137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_137 : (rs_137).all (fn_137 6 1) = true := by decide +kernel
lemma sub_137 : SubRefute 44722196480 6 1 :=
  prove_submat chk_137 (ball_cons sub_51 (ball_nil)) ok_137
def inpw_138 : List W := mkInpw 46892494848 9143595008 [(0x2cb00b000,6)]
abbrev fn_138 (k nu : ℕ) (s : St) : Bool := !noptF 46892494848 9143595008 37748899840 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_138 : List St := (inpw_138.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_138 : checkNode 46892494848 9143595008 37748899840 0x7ffffffff 32 32 6 [(0x2cb00b000,6)] inpw_138 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_138 : (rs_138).all (fn_138 6 1) = true := by decide +kernel
lemma sub_138 : SubRefute 46892494848 6 1 :=
  prove_submat chk_138 (ball_cons sub_36 (ball_nil)) ok_138
def inpw_139 : List W := mkInpw 47256177452 8598323468 [(0xb00b2c,6)]
abbrev fn_139 (k nu : ℕ) (s : St) : Bool := !noptF 47256177452 8598323468 38657853984 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_139 : List St := (inpw_139.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_139 : checkNode 47256177452 8598323468 38657853984 0x7ffffffff 32 32 6 [(0xb00b2c,6)] inpw_139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_139 : (rs_139).all (fn_139 6 1) = true := by decide +kernel
lemma sub_139 : SubRefute 47256177452 6 1 :=
  prove_submat chk_139 (ball_cons sub_16 (ball_nil)) ok_139
def inpw_140 : List W := mkInpw 47982840620 9193914636 [(0xb2c00002c,6)]
abbrev fn_140 (k nu : ℕ) (s : St) : Bool := !noptF 47982840620 9193914636 38788925984 0xfffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_140 : List St := (inpw_140.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_140 : checkNode 47982840620 9193914636 38788925984 0xfffffffff 32 32 6 [(0xb2c00002c,6)] inpw_140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140 : (rs_140).all (fn_140 6 1) = true := by decide +kernel
lemma sub_140 : SubRefute 47982840620 6 1 :=
  prove_submat chk_140 (ball_cons sub_53 (ball_nil)) ok_140
def inpw_141 : List W := mkInpw 47983018028 9193914380 [(0xb2c00002c,6)]
abbrev fn_141 (k nu : ℕ) (s : St) : Bool := !noptF 47983018028 9193914380 38789103648 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_141 : List St := (inpw_141.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_141 : checkNode 47983018028 9193914380 38789103648 0x7ffffffff 32 32 6 [(0xb2c00002c,6)] inpw_141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_141 : (rs_141).all (fn_141 6 1) = true := by decide +kernel
lemma sub_141 : SubRefute 47983018028 6 1 :=
  prove_submat chk_141 (ball_cons sub_53 (ball_nil)) ok_141
def inpw_142 : List W := mkInpw 47994372140 9202302988 [(0x2cb0002c,6),(0xb00b0002c,6),(0xb2c00002c,6),(0xb2cb00000,6)]
abbrev fn_142 (k nu : ℕ) (s : St) : Bool := !noptF 47994372140 9202302988 38792069152 0xfffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_142 : List St := (inpw_142.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_142 : checkNode 47994372140 9202302988 38792069152 0xfffffffff 8521760 8788065 7 [(0x2cb0002c,6),(0xb00b0002c,6),(0xb2c00002c,6),(0xb2cb00000,6)] inpw_142 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_142 : (rs_142).all (fn_142 7 1) = true := by decide +kernel
lemma sub_142 : SubRefute 47994372140 7 1 :=
  prove_submat chk_142 (ball_cons sub_34 (ball_cons sub_52 (ball_cons sub_53 (ball_cons sub_54 (ball_nil))))) ok_142
def inpw_143 : List W := mkInpw 48318385005 8589934924 [(0x34000034d,6)]
abbrev fn_143 (k nu : ℕ) (s : St) : Bool := !noptF 48318385005 8589934924 39728450081 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_143 : List St := (inpw_143.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_143 : checkNode 48318385005 8589934924 39728450081 0x7ffffffff 32 32 6 [(0x34000034d,6)] inpw_143 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_143 : (rs_143).all (fn_143 6 1) = true := by decide +kernel
lemma sub_143 : SubRefute 48318385005 6 1 :=
  prove_submat chk_143 (ball_cons sub_37 (ball_nil)) ok_143
def inpw_144 : List W := mkInpw 50163875886 9193914380 [(0xb2c00002c,6)]
abbrev fn_144 (k nu : ℕ) (s : St) : Bool := !noptF 50163875886 9193914380 40969961506 0x7ffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_144 : List St := (inpw_144.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_144 : checkNode 50163875886 9193914380 40969961506 0x7ffffffff 32 32 6 [(0xb2c00002c,6)] inpw_144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_144 : (rs_144).all (fn_144 6 1) = true := by decide +kernel
lemma sub_144 : SubRefute 50163875886 6 1 :=
  prove_submat chk_144 (ball_cons sub_53 (ball_nil)) ok_144
def inpw_145 : List W := mkInpw 14646720 12595520 [(0x5d75c0,7)]
abbrev fn_145 (k nu : ℕ) (s : St) : Bool := !noptF 14646720 12595520 2051200 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_145 : List St := (inpw_145.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_145 : checkNode 14646720 12595520 2051200 0x3fffffffffffff 32 32 7 [(0x5d75c0,7)] inpw_145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_145 : (rs_145).all (fn_145 7 1) = true := by decide +kernel
lemma sub_145 : SubRefute 14646720 7 1 :=
  prove_submat chk_145 (ball_cons sub_64 (ball_nil)) ok_145
def inpw_146 : List W := mkInpw 15994749 12583244 [(0x74075d,7)]
abbrev fn_146 (k nu : ℕ) (s : St) : Bool := !noptF 15994749 12583244 3411505 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_146 : List St := (inpw_146.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_146 : checkNode 15994749 12583244 3411505 0x3fffffffffffff 32 32 7 [(0x74075d,7)] inpw_146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_146 : (rs_146).all (fn_146 7 1) = true := by decide +kernel
lemma sub_146 : SubRefute 15994749 7 1 :=
  prove_submat chk_146 (ball_cons sub_65 (ball_nil)) ok_146
def inpw_147 : List W := mkInpw 323826899 289419328 [(0x134d3013,7)]
abbrev fn_147 (k nu : ℕ) (s : St) : Bool := !noptF 323826899 289419328 34407571 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_147 : List St := (inpw_147.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_147 : checkNode 323826899 289419328 34407571 0x3fffffffffffff 32 32 7 [(0x134d3013,7)] inpw_147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_147 : (rs_147).all (fn_147 7 1) = true := by decide +kernel
lemma sub_147 : SubRefute 323826899 7 1 :=
  prove_submat chk_147 (ball_cons sub_76 (ball_nil)) ok_147
def inpw_148 : List W := mkInpw 357913941 356520260 [(0x555555,7)]
abbrev fn_148 (k nu : ℕ) (s : St) : Bool := !noptF 357913941 356520260 1393681 0xffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_148 : List St := (inpw_148.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_148 : checkNode 357913941 356520260 1393681 0xffffffffffffff 32 32 7 [(0x555555,7)] inpw_148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_148 : (rs_148).all (fn_148 7 1) = true := by decide +kernel
lemma sub_148 : SubRefute 357913941 7 1 :=
  prove_submat chk_148 (ball_cons sub_62 (ball_nil)) ok_148
def inpw_149 : List W := mkInpw 477218588 339738892 [(0x1c70071c,7)]
abbrev fn_149 (k nu : ℕ) (s : St) : Bool := !noptF 477218588 339738892 137479696 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_149 : List St := (inpw_149.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_149 : checkNode 477218588 339738892 137479696 0x3fffffffffffff 32 32 7 [(0x1c70071c,7)] inpw_149 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_149 : (rs_149).all (fn_149 7 1) = true := by decide +kernel
lemma sub_149 : SubRefute 477218588 7 1 :=
  prove_submat chk_149 (ball_cons sub_86 (ball_nil)) ok_149
def inpw_150 : List W := mkInpw 528220191 356515852 [(0x1d74001d,7)]
abbrev fn_150 (k nu : ℕ) (s : St) : Bool := !noptF 528220191 356515852 171704339 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_150 : List St := (inpw_150.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_150 : checkNode 528220191 356515852 171704339 0x3fffffffffffff 32 32 7 [(0x1d74001d,7)] inpw_150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_150 : (rs_150).all (fn_150 7 1) = true := by decide +kernel
lemma sub_150 : SubRefute 528220191 7 1 :=
  prove_submat chk_150 (ball_cons sub_90 (ball_nil)) ok_150
def inpw_151 : List W := mkInpw 528347136 356528128 [(0x175d7000,7)]
abbrev fn_151 (k nu : ℕ) (s : St) : Bool := !noptF 528347136 356528128 171819008 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_151 : List St := (inpw_151.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_151 : checkNode 528347136 356528128 171819008 0x3fffffffffffff 32 32 7 [(0x175d7000,7)] inpw_151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_151 : (rs_151).all (fn_151 7 1) = true := by decide +kernel
lemma sub_151 : SubRefute 528347136 7 1 :=
  prove_submat chk_151 (ball_cons sub_82 (ball_nil)) ok_151
def inpw_152 : List W := mkInpw 596523235 562049088 [(0x238e3023,7)]
abbrev fn_152 (k nu : ℕ) (s : St) : Bool := !noptF 596523235 562049088 34474147 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_152 : List St := (inpw_152.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_152 : checkNode 596523235 562049088 34474147 0x3fffffffffffff 32 32 7 [(0x238e3023,7)] inpw_152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_152 : (rs_152).all (fn_152 7 1) = true := by decide +kernel
lemma sub_152 : SubRefute 596523235 7 1 :=
  prove_submat chk_152 (ball_cons sub_93 (ball_nil)) ok_152
def inpw_153 : List W := mkInpw 630610277 629150020 [(0x965965,7)]
abbrev fn_153 (k nu : ℕ) (s : St) : Bool := !noptF 630610277 629150020 1460257 0xffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_153 : List St := (inpw_153.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_153 : checkNode 630610277 629150020 1460257 0xffffffffffffff 32 32 7 [(0x965965,7)] inpw_153 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_153 : (rs_153).all (fn_153 7 1) = true := by decide +kernel
lemma sub_153 : SubRefute 630610277 7 1 :=
  prove_submat chk_153 (ball_cons sub_68 (ball_nil)) ok_153
def inpw_154 : List W := mkInpw 800849967 629145612 [(0x2db4002d,7)]
abbrev fn_154 (k nu : ℕ) (s : St) : Bool := !noptF 800849967 629145612 171704355 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_154 : List St := (inpw_154.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_154 : checkNode 800849967 629145612 171704355 0x3fffffffffffff 32 32 7 [(0x2db4002d,7)] inpw_154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_154 : (rs_154).all (fn_154 7 1) = true := by decide +kernel
lemma sub_154 : SubRefute 800849967 7 1 :=
  prove_submat chk_154 (ball_cons sub_106 (ball_nil)) ok_154
def inpw_155 : List W := mkInpw 801042432 629157888 [(0x279e7000,7)]
abbrev fn_155 (k nu : ℕ) (s : St) : Bool := !noptF 801042432 629157888 171884544 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_155 : List St := (inpw_155.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_155 : checkNode 801042432 629157888 171884544 0x3fffffffffffff 32 32 7 [(0x279e7000,7)] inpw_155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_155 : (rs_155).all (fn_155 7 1) = true := by decide +kernel
lemma sub_155 : SubRefute 801042432 7 1 :=
  prove_submat chk_155 (ball_cons sub_99 (ball_nil)) ok_155
def inpw_156 : List W := mkInpw 937390080 901787648 [(0x175d7000,7)]
abbrev fn_156 (k nu : ℕ) (s : St) : Bool := !noptF 937390080 901787648 35602432 0xffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_156 : List St := (inpw_156.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_156 : checkNode 937390080 901787648 35602432 0xffffffffffffff 32 32 7 [(0x175d7000,7)] inpw_156 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_156 : (rs_156).all (fn_156 7 1) = true := by decide +kernel
lemma sub_156 : SubRefute 937390080 7 1 :=
  prove_submat chk_156 (ball_cons sub_82 (ball_nil)) ok_156
def inpw_157 : List W := mkInpw 1039401021 901775372 [(0x1d74001d,7)]
abbrev fn_157 (k nu : ℕ) (s : St) : Bool := !noptF 1039401021 901775372 137625649 0xffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_157 : List St := (inpw_157.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_157 : checkNode 1039401021 901775372 137625649 0xffffffffffffff 32 32 7 [(0x1d74001d,7)] inpw_157 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_157 : (rs_157).all (fn_157 7 1) = true := by decide +kernel
lemma sub_157 : SubRefute 1039401021 7 1 :=
  prove_submat chk_157 (ball_cons sub_90 (ball_nil)) ok_157
def inpw_158 : List W := mkInpw 20724921536 289419328 [(0x134d34c0,7)]
abbrev fn_158 (k nu : ℕ) (s : St) : Bool := !noptF 20724921536 289419328 20435502208 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_158 : List St := (inpw_158.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_158 : checkNode 20724921536 289419328 20435502208 0x3fffffffffffff 32 32 7 [(0x134d34c0,7)] inpw_158 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_158 : (rs_158).all (fn_158 7 1) = true := by decide +kernel
lemma sub_158 : SubRefute 20724921536 7 1 :=
  prove_submat chk_158 (ball_cons sub_77 (ball_nil)) ok_158
def inpw_159 : List W := mkInpw 27269632025 8879345672 [(0x19659019,7)]
abbrev fn_159 (k nu : ℕ) (s : St) : Bool := !noptF 27269632025 8879345672 18390286353 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_159 : List St := (inpw_159.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_159 : checkNode 27269632025 8879345672 18390286353 0x3fffffffffffff 32 32 7 [(0x19659019,7)] inpw_159 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_159 : (rs_159).all (fn_159 7 1) = true := by decide +kernel
lemma sub_159 : SubRefute 27269632025 7 1 :=
  prove_submat chk_159 (ball_cons sub_83 (ball_nil)) ok_159
def inpw_160 : List W := mkInpw 30534649628 8925479180 [(0x71c00071c,7)]
abbrev fn_160 (k nu : ℕ) (s : St) : Bool := !noptF 30534649628 8925479180 21609170448 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_160 : List St := (inpw_160.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_160 : checkNode 30534649628 8925479180 21609170448 0x3fffffffffffff 32 32 7 [(0x71c00071c,7)] inpw_160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_160 : (rs_160).all (fn_160 7 1) = true := by decide +kernel
lemma sub_160 : SubRefute 30534649628 7 1 :=
  prove_submat chk_160 (ball_cons sub_126 (ball_nil)) ok_160
def inpw_161 : List W := mkInpw 38177487040 562049088 [(0x238e38c0,7)]
abbrev fn_161 (k nu : ℕ) (s : St) : Bool := !noptF 38177487040 562049088 37615437952 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_161 : List St := (inpw_161.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_161 : checkNode 38177487040 562049088 37615437952 0x3fffffffffffff 32 32 7 [(0x238e38c0,7)] inpw_161 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_161 : (rs_161).all (fn_161 7 1) = true := by decide +kernel
lemma sub_161 : SubRefute 38177487040 7 1 :=
  prove_submat chk_161 (ball_cons sub_94 (ball_nil)) ok_161
def inpw_162 : List W := mkInpw 44722196521 9151975432 [(0x29a69029,7)]
abbrev fn_162 (k nu : ℕ) (s : St) : Bool := !noptF 44722196521 9151975432 35570221089 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_162 : List St := (inpw_162.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_162 : checkNode 44722196521 9151975432 35570221089 0x3fffffffffffff 32 32 7 [(0x29a69029,7)] inpw_162 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_162 : (rs_162).all (fn_162 7 1) = true := by decide +kernel
lemma sub_162 : SubRefute 44722196521 7 1 :=
  prove_submat chk_162 (ball_cons sub_100 (ball_nil)) ok_162
def inpw_163 : List W := mkInpw 47983020844 9193914636 [(0xb2c000b2c,7)]
abbrev fn_163 (k nu : ℕ) (s : St) : Bool := !noptF 47983020844 9193914636 38789106208 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_163 : List St := (inpw_163.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_163 : checkNode 47983020844 9193914636 38789106208 0x3fffffffffffff 32 32 7 [(0xb2c000b2c,7)] inpw_163 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_163 : (rs_163).all (fn_163 7 1) = true := by decide +kernel
lemma sub_163 : SubRefute 47983020844 7 1 :=
  prove_submat chk_163 (ball_cons sub_140 (ball_nil)) ok_163
def inpw_164 : List W := mkInpw 6125015 4206916 [(0x175d7,7),(0x1c71c7,7),(0x555555,7),(0x5d75c0,7)]
abbrev fn_164 (k nu : ℕ) (s : St) : Bool := !noptF 6125015 4206916 1918099 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_164 : List St := (inpw_164.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_164 : checkNode 6125015 4206916 1918099 0xfffffffffffffff 8521760 8788065 8 [(0x175d7,7),(0x1c71c7,7),(0x555555,7),(0x5d75c0,7)] inpw_164 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_164 : (rs_164).all (fn_164 8 1) = true := by decide +kernel
lemma sub_164 : SubRefute 6125015 8 1 :=
  prove_submat chk_164 (ball_cons sub_56 (ball_cons sub_60 (ball_cons sub_62 (ball_cons sub_64 (ball_nil))))) ok_164
def inpw_165 : List W := mkInpw 7722845 4198732 [(0x1d75d,7),(0x34d34d,7),(0x555555,7),(0x74075d,7)]
abbrev fn_165 (k nu : ℕ) (s : St) : Bool := !noptF 7722845 4198732 3524113 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_165 : List St := (inpw_165.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_165 : checkNode 7722845 4198732 3524113 0xfffffffffffffff 8521760 8788065 8 [(0x1d75d,7),(0x34d34d,7),(0x555555,7),(0x74075d,7)] inpw_165 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_165 : (rs_165).all (fn_165 8 1) = true := by decide +kernel
lemma sub_165 : SubRefute 7722845 8 1 :=
  prove_submat chk_165 (ball_cons sub_57 (ball_cons sub_61 (ball_cons sub_62 (ball_cons sub_65 (ball_nil))))) ok_165
def inpw_166 : List W := mkInpw 7989150 4202764 [(0xe38e,6),(0x70071c,6),(0x596596,6),(0x79e01e,6)]
abbrev fn_166 (k nu : ℕ) (s : St) : Bool := !noptF 7989150 4202764 3786386 0x7fffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_166 : List St := (inpw_166.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_166 : checkNode 7989150 4202764 3786386 0x7fffffffffffff 8521760 8788065 7 [(0xe38e,6),(0x70071c,6),(0x596596,6),(0x79e01e,6)] inpw_166 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_166 : (rs_166).all (fn_166 7 1) = true := by decide +kernel
lemma sub_166 : SubRefute 7989150 7 1 :=
  prove_submat chk_166 (ball_cons sub_3 (ball_cons sub_10 (ball_cons sub_63 (ball_cons sub_67 (ball_nil))))) ok_166
def inpw_167 : List W := mkInpw 10385895 8401220 [(0x279e7,7),(0x1c71c7,7),(0x965965,7),(0x9e79c0,7)]
abbrev fn_167 (k nu : ℕ) (s : St) : Bool := !noptF 10385895 8401220 1984675 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_167 : List St := (inpw_167.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_167 : checkNode 10385895 8401220 1984675 0xfffffffffffffff 8521760 8788065 8 [(0x279e7,7),(0x1c71c7,7),(0x965965,7),(0x9e79c0,7)] inpw_167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_167 : (rs_167).all (fn_167 8 1) = true := by decide +kernel
lemma sub_167 : SubRefute 10385895 8 1 :=
  prove_submat chk_167 (ball_cons sub_58 (ball_cons sub_60 (ball_cons sub_68 (ball_cons sub_69 (ball_nil))))) ok_167
def inpw_168 : List W := mkInpw 11983725 8393036 [(0x2db6d,7),(0x34d34d,7),(0x965965,7),(0xb40b6d,7)]
abbrev fn_168 (k nu : ℕ) (s : St) : Bool := !noptF 11983725 8393036 3590689 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_168 : List St := (inpw_168.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_168 : checkNode 11983725 8393036 3590689 0xfffffffffffffff 8521760 8788065 8 [(0x2db6d,7),(0x34d34d,7),(0x965965,7),(0xb40b6d,7)] inpw_168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_168 : (rs_168).all (fn_168 8 1) = true := by decide +kernel
lemma sub_168 : SubRefute 11983725 8 1 :=
  prove_submat chk_168 (ball_cons sub_59 (ball_cons sub_61 (ball_cons sub_68 (ball_cons sub_70 (ball_nil))))) ok_168
def inpw_169 : List W := mkInpw 14114165 12587332 [(0x555555,7)]
abbrev fn_169 (k nu : ℕ) (s : St) : Bool := !noptF 14114165 12587332 1526833 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_169 : List St := (inpw_169.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_169 : checkNode 14114165 12587332 1526833 0xfffffffffffffff 32 32 7 [(0x555555,7)] inpw_169 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_169 : (rs_169).all (fn_169 7 1) = true := by decide +kernel
lemma sub_169 : SubRefute 14114165 7 1 :=
  prove_submat chk_169 (ball_cons sub_62 (ball_nil)) ok_169
def inpw_170 : List W := mkInpw 385971671 352334148 [(0x175d7,7)]
abbrev fn_170 (k nu : ℕ) (s : St) : Bool := !noptF 385971671 352334148 33637523 0xffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_170 : List St := (inpw_170.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_170 : checkNode 385971671 352334148 33637523 0xffffffffffffffff 32 32 7 [(0x175d7,7)] inpw_170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_170 : (rs_170).all (fn_170 7 1) = true := by decide +kernel
lemma sub_170 : SubRefute 385971671 7 1 :=
  prove_submat chk_170 (ball_cons sub_56 (ball_nil)) ok_170
def inpw_171 : List W := mkInpw 391999511 356528132 [(0x71c7007,7),(0x134d3013,7),(0x16596016,7),(0x17017017,7)]
abbrev fn_171 (k nu : ℕ) (s : St) : Bool := !noptF 391999511 356528132 35471379 0x7fffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_171 : List St := (inpw_171.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_171 : checkNode 391999511 356528132 35471379 0x7fffffffffffffff 8521760 8788065 8 [(0x71c7007,7),(0x134d3013,7),(0x16596016,7),(0x17017017,7)] inpw_171 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_171 : (rs_171).all (fn_171 8 1) = true := by decide +kernel
lemma sub_171 : SubRefute 391999511 8 1 :=
  prove_submat chk_171 (ball_cons sub_73 (ball_cons sub_76 (ball_cons sub_79 (ball_cons sub_80 (ball_nil))))) ok_171
def inpw_172 : List W := mkInpw 453097179 285225032 [(0x1b01b01b,7)]
abbrev fn_172 (k nu : ℕ) (s : St) : Bool := !noptF 453097179 285225032 167872147 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_172 : List St := (inpw_172.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_172 : checkNode 453097179 285225032 167872147 0xfffffffffffffff 32 32 7 [(0x1b01b01b,7)] inpw_172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_172 : (rs_172).all (fn_172 7 1) = true := by decide +kernel
lemma sub_172 : SubRefute 453097179 7 1 :=
  prove_submat chk_172 (ball_cons sub_84 (ball_nil)) ok_172
def inpw_173 : List W := mkInpw 460173339 289419272 [(0x134d3013,7),(0x19659019,7),(0x1b01b01b,7),(0x1b6db000,7)]
abbrev fn_173 (k nu : ℕ) (s : St) : Bool := !noptF 460173339 289419272 170754067 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_173 : List St := (inpw_173.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_173 : checkNode 460173339 289419272 170754067 0xfffffffffffffff 8521760 8788065 8 [(0x134d3013,7),(0x19659019,7),(0x1b01b01b,7),(0x1b6db000,7)] inpw_173 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_173 : (rs_173).all (fn_173 8 1) = true := by decide +kernel
lemma sub_173 : SubRefute 460173339 8 1 :=
  prove_submat chk_173 (ball_cons sub_76 (ball_cons sub_83 (ball_cons sub_84 (ball_cons sub_85 (ball_nil))))) ok_173
def inpw_174 : List W := mkInpw 486659933 352325964 [(0x1d75d,7)]
abbrev fn_174 (k nu : ℕ) (s : St) : Bool := !noptF 486659933 352325964 134333969 0xffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_174 : List St := (inpw_174.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_174 : checkNode 486659933 352325964 134333969 0xffffffffffffffff 32 32 7 [(0x1d75d,7)] inpw_174 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_174 : (rs_174).all (fn_174 7 1) = true := by decide +kernel
lemma sub_174 : SubRefute 486659933 7 1 :=
  prove_submat chk_174 (ball_cons sub_57 (ball_nil)) ok_174
def inpw_175 : List W := mkInpw 494260253 356519948 [(0xd34d00d,7),(0x19659019,7),(0x1c71c01c,7),(0x1d01d01d,7)]
abbrev fn_175 (k nu : ℕ) (s : St) : Bool := !noptF 494260253 356519948 137740305 0x7fffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_175 : List St := (inpw_175.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_175 : checkNode 494260253 356519948 137740305 0x7fffffffffffffff 8521760 8788065 8 [(0xd34d00d,7),(0x19659019,7),(0x1c71c01c,7),(0x1d01d01d,7)] inpw_175 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_175 : (rs_175).all (fn_175 8 1) = true := by decide +kernel
lemma sub_175 : SubRefute 494260253 8 1 :=
  prove_submat chk_175 (ball_cons sub_74 (ball_cons sub_83 (ball_cons sub_87 (ball_cons sub_89 (ball_nil))))) ok_175
def inpw_176 : List W := mkInpw 494262080 356520256 [(0x15555540,7)]
abbrev fn_176 (k nu : ℕ) (s : St) : Bool := !noptF 494262080 356520256 137741824 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_176 : List St := (inpw_176.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_176 : checkNode 494262080 356520256 137741824 0x7fffffffffffffff 32 32 7 [(0x15555540,7)] inpw_176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_176 : (rs_176).all (fn_176 7 1) = true := by decide +kernel
lemma sub_176 : SubRefute 494262080 7 1 :=
  prove_submat chk_176 (ball_cons sub_78 (ball_nil)) ok_176
def inpw_177 : List W := mkInpw 503441310 335552780 [(0x1e01e01e,7)]
abbrev fn_177 (k nu : ℕ) (s : St) : Bool := !noptF 503441310 335552780 167888530 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_177 : List St := (inpw_177.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_177 : checkNode 503441310 335552780 167888530 0xfffffffffffffff 32 32 7 [(0x1e01e01e,7)] inpw_177 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_177 : (rs_177).all (fn_177 7 1) = true := by decide +kernel
lemma sub_177 : SubRefute 503441310 7 1 :=
  prove_submat chk_177 (ball_cons sub_91 (ball_nil)) ok_177
def inpw_178 : List W := mkInpw 511303710 339746828 [(0x16596016,7),(0x1c71c01c,7),(0x1e01e01e,7),(0x1e78001e,7)]
abbrev fn_178 (k nu : ℕ) (s : St) : Bool := !noptF 511303710 339746828 171556882 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_178 : List St := (inpw_178.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_178 : checkNode 511303710 339746828 171556882 0xfffffffffffffff 8521760 8788065 8 [(0x16596016,7),(0x1c71c01c,7),(0x1e01e01e,7),(0x1e78001e,7)] inpw_178 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_178 : (rs_178).all (fn_178 8 1) = true := by decide +kernel
lemma sub_178 : SubRefute 511303710 8 1 :=
  prove_submat chk_178 (ball_cons sub_79 (ball_cons sub_87 (ball_cons sub_91 (ball_cons sub_92 (ball_nil))))) ok_178
def inpw_179 : List W := mkInpw 654473703 620769604 [(0x279e7,7)]
abbrev fn_179 (k nu : ℕ) (s : St) : Bool := !noptF 654473703 620769604 33704099 0xffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_179 : List St := (inpw_179.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_179 : checkNode 654473703 620769604 33704099 0xffffffffffffffff 32 32 7 [(0x279e7,7)] inpw_179 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_179 : (rs_179).all (fn_179 7 1) = true := by decide +kernel
lemma sub_179 : SubRefute 654473703 7 1 :=
  prove_submat chk_179 (ball_cons sub_58 (ball_nil)) ok_179
def inpw_180 : List W := mkInpw 664694823 629157892 [(0x71c7007,7),(0x238e3023,7),(0x269a6026,7),(0x27027027,7)]
abbrev fn_180 (k nu : ℕ) (s : St) : Bool := !noptF 664694823 629157892 35536931 0x7fffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_180 : List St := (inpw_180.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_180 : checkNode 664694823 629157892 35536931 0x7fffffffffffffff 8521760 8788065 8 [(0x71c7007,7),(0x238e3023,7),(0x269a6026,7),(0x27027027,7)] inpw_180 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_180 : (rs_180).all (fn_180 8 1) = true := by decide +kernel
lemma sub_180 : SubRefute 664694823 8 1 :=
  prove_submat chk_180 (ball_cons sub_73 (ball_cons sub_93 (ball_cons sub_96 (ball_cons sub_97 (ball_nil))))) ok_180
def inpw_181 : List W := mkInpw 721599211 553660488 [(0x2b02b02b,7)]
abbrev fn_181 (k nu : ℕ) (s : St) : Bool := !noptF 721599211 553660488 167938723 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_181 : List St := (inpw_181.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_181 : checkNode 721599211 553660488 167938723 0xfffffffffffffff 32 32 7 [(0x2b02b02b,7)] inpw_181 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_181 : (rs_181).all (fn_181 7 1) = true := by decide +kernel
lemma sub_181 : SubRefute 721599211 7 1 :=
  prove_submat chk_181 (ball_cons sub_101 (ball_nil)) ok_181
def inpw_182 : List W := mkInpw 732868651 562049032 [(0x238e3023,7),(0x29a69029,7),(0x2b02b02b,7),(0x2baeb000,7)]
abbrev fn_182 (k nu : ℕ) (s : St) : Bool := !noptF 732868651 562049032 170819619 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_182 : List St := (inpw_182.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_182 : checkNode 732868651 562049032 170819619 0xfffffffffffffff 8521760 8788065 8 [(0x238e3023,7),(0x29a69029,7),(0x2b02b02b,7),(0x2baeb000,7)] inpw_182 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_182 : (rs_182).all (fn_182 8 1) = true := by decide +kernel
lemma sub_182 : SubRefute 732868651 8 1 :=
  prove_submat chk_182 (ball_cons sub_93 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_102 (ball_nil))))) ok_182
def inpw_183 : List W := mkInpw 766955565 629149708 [(0xd34d00d,7),(0x29a69029,7),(0x2cb2c02c,7),(0x2d02d02d,7)]
abbrev fn_183 (k nu : ℕ) (s : St) : Bool := !noptF 766955565 629149708 137805857 0x7fffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_183 : List St := (inpw_183.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_183 : checkNode 766955565 629149708 137805857 0x7fffffffffffffff 8521760 8788065 8 [(0xd34d00d,7),(0x29a69029,7),(0x2cb2c02c,7),(0x2d02d02d,7)] inpw_183 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_183 : (rs_183).all (fn_183 8 1) = true := by decide +kernel
lemma sub_183 : SubRefute 766955565 8 1 :=
  prove_submat chk_183 (ball_cons sub_74 (ball_cons sub_100 (ball_cons sub_103 (ball_cons sub_105 (ball_nil))))) ok_183
def inpw_184 : List W := mkInpw 766958400 629150016 [(0x25965940,7)]
abbrev fn_184 (k nu : ℕ) (s : St) : Bool := !noptF 766958400 629150016 137808384 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_184 : List St := (inpw_184.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_184 : checkNode 766958400 629150016 137808384 0x7fffffffffffffff 32 32 7 [(0x25965940,7)] inpw_184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_184 : (rs_184).all (fn_184 7 1) = true := by decide +kernel
lemma sub_184 : SubRefute 766958400 7 1 :=
  prove_submat chk_184 (ball_cons sub_95 (ball_nil)) ok_184
def inpw_185 : List W := mkInpw 783999022 612376588 [(0x269a6026,7),(0x2cb2c02c,7),(0x2e02e02e,7),(0x2eb8002e,7)]
abbrev fn_185 (k nu : ℕ) (s : St) : Bool := !noptF 783999022 612376588 171622434 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_185 : List St := (inpw_185.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_185 : checkNode 783999022 612376588 171622434 0xfffffffffffffff 8521760 8788065 8 [(0x269a6026,7),(0x2cb2c02c,7),(0x2e02e02e,7),(0x2eb8002e,7)] inpw_185 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_185 : (rs_185).all (fn_185 8 1) = true := by decide +kernel
lemma sub_185 : SubRefute 783999022 8 1 :=
  prove_submat chk_185 (ball_cons sub_96 (ball_cons sub_103 (ball_cons sub_107 (ball_cons sub_108 (ball_nil))))) ok_185
def inpw_186 : List W := mkInpw 869216307 834678784 [(0x134d3013,7)]
abbrev fn_186 (k nu : ℕ) (s : St) : Bool := !noptF 869216307 834678784 34537523 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_186 : List St := (inpw_186.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_186 : checkNode 869216307 834678784 34537523 0x7fffffffffffffff 32 32 7 [(0x134d3013,7)] inpw_186 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_186 : (rs_186).all (fn_186 7 1) = true := by decide +kernel
lemma sub_186 : SubRefute 869216307 7 1 :=
  prove_submat chk_186 (ball_cons sub_76 (ball_nil)) ok_186
def inpw_187 : List W := mkInpw 1022607420 884998156 [(0x1c71c01c,7)]
abbrev fn_187 (k nu : ℕ) (s : St) : Bool := !noptF 1022607420 884998156 137609264 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_187 : List St := (inpw_187.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_187 : checkNode 1022607420 884998156 137609264 0x7fffffffffffffff 32 32 7 [(0x1c71c01c,7)] inpw_187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_187 : (rs_187).all (fn_187 7 1) = true := by decide +kernel
lemma sub_187 : SubRefute 1022607420 7 1 :=
  prove_submat chk_187 (ball_cons sub_87 (ball_nil)) ok_187
def inpw_188 : List W := mkInpw 16106189775 8589947212 [(0xf3cf,8)]
abbrev fn_188 (k nu : ℕ) (s : St) : Bool := !noptF 16106189775 8589947212 7516242563 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_188 : List St := (inpw_188.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_188 : checkNode 16106189775 8589947212 7516242563 0x7fffffffffffffff 32 32 8 [(0xf3cf,8)] inpw_188 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_188 : (rs_188).all (fn_188 8 1) = true := by decide +kernel
lemma sub_188 : SubRefute 16106189775 8 1 :=
  prove_submat chk_188 (ball_cons sub_55 (ball_nil)) ok_188
def inpw_189 : List W := mkInpw 16357847055 8673832972 [(0xf00f00f,8)]
abbrev fn_189 (k nu : ℕ) (s : St) : Bool := !noptF 16357847055 8673832972 7684014083 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_189 : List St := (inpw_189.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_189 : checkNode 16357847055 8673832972 7684014083 0x7fffffffffffffff 32 32 8 [(0xf00f00f,8)] inpw_189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_189 : (rs_189).all (fn_189 8 1) = true := by decide +kernel
lemma sub_189 : SubRefute 16357847055 8 1 :=
  prove_submat chk_189 (ball_cons sub_75 (ball_nil)) ok_189
def inpw_190 : List W := mkInpw 25082033600 352334144 [(0x170175c0,7)]
abbrev fn_190 (k nu : ℕ) (s : St) : Bool := !noptF 25082033600 352334144 24729699456 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_190 : List St := (inpw_190.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_190 : checkNode 25082033600 352334144 24729699456 0x7fffffffffffffff 32 32 7 [(0x170175c0,7)] inpw_190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_190 : (rs_190).all (fn_190 7 1) = true := by decide +kernel
lemma sub_190 : SubRefute 25082033600 7 1 :=
  prove_submat chk_190 (ball_cons sub_81 (ball_nil)) ok_190
def inpw_191 : List W := mkInpw 28998219456 8594141248 [(0x4d34c0,6),(0x2c000b2c0,6),(0x640659640,6),(0x6c06db000,6)]
abbrev fn_191 (k nu : ℕ) (s : St) : Bool := !noptF 28998219456 8594141248 20404078208 0x7fffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_191 : List St := (inpw_191.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_191 : checkNode 28998219456 8594141248 20404078208 0x7fffffffffffff 8521760 8788065 7 [(0x4d34c0,6),(0x2c000b2c0,6),(0x640659640,6),(0x6c06db000,6)] inpw_191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_191 : (rs_191).all (fn_191 7 1) = true := by decide +kernel
lemma sub_191 : SubRefute 28998219456 7 1 :=
  prove_submat chk_191 (ball_cons sub_4 (ball_cons sub_35 (ball_cons sub_118 (ball_cons sub_123 (ball_nil))))) ok_191
def inpw_192 : List W := mkInpw 29444124699 8875159560 [(0x1b01b01b,7)]
abbrev fn_192 (k nu : ℕ) (s : St) : Bool := !noptF 29444124699 8875159560 20568965139 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_192 : List St := (inpw_192.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_192 : checkNode 29444124699 8875159560 20568965139 0xfffffffffffffff 32 32 7 [(0x1b01b01b,7)] inpw_192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_192 : (rs_192).all (fn_192 7 1) = true := by decide +kernel
lemma sub_192 : SubRefute 29444124699 7 1 :=
  prove_submat chk_192 (ball_cons sub_84 (ball_nil)) ok_192
def inpw_193 : List W := mkInpw 29451202560 8879353856 [(0x1b6db000,7),(0x4d34d3000,7),(0x659659000,7),(0x6db01b000,7)]
abbrev fn_193 (k nu : ℕ) (s : St) : Bool := !noptF 29451202560 8879353856 20571848704 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_193 : List St := (inpw_193.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_193 : checkNode 29451202560 8879353856 20571848704 0xfffffffffffffff 8521760 8788065 8 [(0x1b6db000,7),(0x4d34d3000,7),(0x659659000,7),(0x6db01b000,7)] inpw_193 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_193 : (rs_193).all (fn_193 8 1) = true := by decide +kernel
lemma sub_193 : SubRefute 29451202560 8 1 :=
  prove_submat chk_193 (ball_cons sub_85 (ball_cons sub_116 (ball_cons sub_122 (ball_cons sub_124 (ball_nil))))) ok_193
def inpw_194 : List W := mkInpw 31146116957 8594129228 [(0x74075d,7),(0x34034034d,7),(0x70070071c,7),(0x74000075d,7)]
abbrev fn_194 (k nu : ℕ) (s : St) : Bool := !noptF 31146116957 8594129228 22551987729 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_194 : List St := (inpw_194.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_194 : checkNode 31146116957 8594129228 22551987729 0xfffffffffffffff 8521760 8788065 8 [(0x74075d,7),(0x34034034d,7),(0x70070071c,7),(0x74000075d,7)] inpw_194 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_194 : (rs_194).all (fn_194 8 1) = true := by decide +kernel
lemma sub_194 : SubRefute 31146116957 8 1 :=
  prove_submat chk_194 (ball_cons sub_65 (ball_cons sub_110 (ball_cons sub_125 (ball_cons sub_129 (ball_nil))))) ok_194
def inpw_195 : List W := mkInpw 31146233885 8594133004 [(0x34000d00d,6),(0x70070001c,6),(0x75d01d,6),(0x640659019,6)]
abbrev fn_195 (k nu : ℕ) (s : St) : Bool := !noptF 31146233885 8594133004 22552100881 0x7fffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_195 : List St := (inpw_195.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_195 : checkNode 31146233885 8594133004 22552100881 0x7fffffffffffff 8521760 8788065 7 [(0x34000d00d,6),(0x70070001c,6),(0x75d01d,6),(0x640659019,6)] inpw_195 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_195 : (rs_195).all (fn_195 7 1) = true := by decide +kernel
lemma sub_195 : SubRefute 31146233885 7 1 :=
  prove_submat chk_195 (ball_cons sub_38 (ball_cons sub_47 (ball_cons sub_66 (ball_cons sub_117 (ball_nil))))) ok_195
def inpw_196 : List W := mkInpw 31625054045 8942256460 [(0x1d00075d,7),(0x34d00034d,7),(0x659000659,7),(0x71c00071c,7)]
abbrev fn_196 (k nu : ℕ) (s : St) : Bool := !noptF 31625054045 8942256460 22682797585 0xffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_196 : List St := (inpw_196.sublists.filter (okRoot 0xffffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_196 : checkNode 31625054045 8942256460 22682797585 0xffffffffffffffff 8521760 8788065 8 [(0x1d00075d,7),(0x34d00034d,7),(0x659000659,7),(0x71c00071c,7)] inpw_196 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_196 : (rs_196).all (fn_196 8 1) = true := by decide +kernel
lemma sub_196 : SubRefute 31625054045 8 1 :=
  prove_submat chk_196 (ball_cons sub_88 (ball_cons sub_111 (ball_cons sub_119 (ball_cons sub_126 (ball_nil))))) ok_196
def inpw_197 : List W := mkInpw 31625170973 8942260236 [(0x34d00d00d,8)]
abbrev fn_197 (k nu : ℕ) (s : St) : Bool := !noptF 31625170973 8942260236 22682910737 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_197 : List St := (inpw_197.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_197 : checkNode 31625170973 8942260236 22682910737 0x7fffffffffffffff 32 32 8 [(0x34d00d00d,8)] inpw_197 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_197 : (rs_197).all (fn_197 8 1) = true := by decide +kernel
lemma sub_197 : SubRefute 31625170973 8 1 :=
  prove_submat chk_197 (ball_cons sub_112 (ball_nil)) ok_197
def inpw_198 : List W := mkInpw 31632654365 8946450444 [(0x71c70001c,8)]
abbrev fn_198 (k nu : ℕ) (s : St) : Bool := !noptF 31632654365 8946450444 22686203921 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_198 : List St := (inpw_198.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_198 : checkNode 31632654365 8946450444 22686203921 0x7fffffffffffffff 32 32 8 [(0x71c70001c,8)] inpw_198 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_198 : (rs_198).all (fn_198 8 1) = true := by decide +kernel
lemma sub_198 : SubRefute 31632654365 8 1 :=
  prove_submat chk_198 (ball_cons sub_128 (ball_nil)) ok_198
def inpw_199 : List W := mkInpw 31632773120 8946454528 [(0x659659000,7)]
abbrev fn_199 (k nu : ℕ) (s : St) : Bool := !noptF 31632773120 8946454528 22686318592 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_199 : List St := (inpw_199.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_199 : checkNode 31632773120 8946454528 22686318592 0xfffffffffffffff 32 32 7 [(0x659659000,7)] inpw_199 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_199 : (rs_199).all (fn_199 7 1) = true := by decide +kernel
lemma sub_199 : SubRefute 31632773120 7 1 :=
  prove_submat chk_199 (ball_cons sub_122 (ball_nil)) ok_199
def inpw_200 : List W := mkInpw 32715694110 8925487116 [(0x1e01e01e,7),(0x38e00e00e,7),(0x71c01c01c,7),(0x79e00001e,7)]
abbrev fn_200 (k nu : ℕ) (s : St) : Bool := !noptF 32715694110 8925487116 23790206994 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_200 : List St := (inpw_200.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_200 : checkNode 32715694110 8925487116 23790206994 0xfffffffffffffff 8521760 8788065 8 [(0x1e01e01e,7),(0x38e00e00e,7),(0x71c01c01c,7),(0x79e00001e,7)] inpw_200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_200 : (rs_200).all (fn_200 8 1) = true := by decide +kernel
lemma sub_200 : SubRefute 32715694110 8 1 :=
  prove_submat chk_200 (ball_cons sub_91 (ball_cons sub_114 (ball_cons sub_127 (ball_cons sub_130 (ball_nil))))) ok_200
def inpw_201 : List W := mkInpw 32715696000 8925487360 [(0x16016580,6),(0x71c000700,6),(0x38e00e380,6),(0x79e01e000,6)]
abbrev fn_201 (k nu : ℕ) (s : St) : Bool := !noptF 32715696000 8925487360 23790208640 0x7fffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_201 : List St := (inpw_201.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_201 : checkNode 32715696000 8925487360 23790208640 0x7fffffffffffff 8521760 8788065 7 [(0x16016580,6),(0x71c000700,6),(0x38e00e380,6),(0x79e01e000,6)] inpw_201 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_201 : (rs_201).all (fn_201 7 1) = true := by decide +kernel
lemma sub_201 : SubRefute 32715696000 7 1 :=
  prove_submat chk_201 (ball_cons sub_23 (ball_cons sub_49 (ball_cons sub_115 (ball_cons sub_131 (ball_nil))))) ok_201
def inpw_202 : List W := mkInpw 42530404800 620769600 [(0x270279c0,7)]
abbrev fn_202 (k nu : ℕ) (s : St) : Bool := !noptF 42530404800 620769600 41909635200 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_202 : List St := (inpw_202.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_202 : checkNode 42530404800 620769600 41909635200 0x7fffffffffffffff 32 32 7 [(0x270279c0,7)] inpw_202 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_202 : (rs_202).all (fn_202 7 1) = true := by decide +kernel
lemma sub_202 : SubRefute 42530404800 7 1 :=
  prove_submat chk_202 (ball_cons sub_98 (ball_nil)) ok_202
def inpw_203 : List W := mkInpw 46892494891 9143595016 [(0x2b02b02b,7)]
abbrev fn_203 (k nu : ℕ) (s : St) : Bool := !noptF 46892494891 9143595016 37748899875 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_203 : List St := (inpw_203.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_203 : checkNode 46892494891 9143595016 37748899875 0xfffffffffffffff 32 32 7 [(0x2b02b02b,7)] inpw_203 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_203 : (rs_203).all (fn_203 7 1) = true := by decide +kernel
lemma sub_203 : SubRefute 46892494891 7 1 :=
  prove_submat chk_203 (ball_cons sub_101 (ball_nil)) ok_203
def inpw_204 : List W := mkInpw 46903767040 9151983616 [(0x2baeb000,7),(0x8e38e3000,7),(0xa69a69000,7),(0xaeb02b000,7)]
abbrev fn_204 (k nu : ℕ) (s : St) : Bool := !noptF 46903767040 9151983616 37751783424 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_204 : List St := (inpw_204.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_204 : checkNode 46903767040 9151983616 37751783424 0xfffffffffffffff 8521760 8788065 8 [(0x2baeb000,7),(0x8e38e3000,7),(0xa69a69000,7),(0xaeb02b000,7)] inpw_204 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_204 : (rs_204).all (fn_204 8 1) = true := by decide +kernel
lemma sub_204 : SubRefute 46903767040 8 1 :=
  prove_submat chk_204 (ball_cons sub_102 (ball_cons sub_132 (ball_cons sub_137 (ball_cons sub_138 (ball_nil))))) ok_204
def inpw_205 : List W := mkInpw 48330181485 8598323532 [(0xb40b6d,7),(0x34034034d,7),(0xb00b00b2c,7),(0xb40000b6d,7)]
abbrev fn_205 (k nu : ℕ) (s : St) : Bool := !noptF 48330181485 8598323532 39731857953 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_205 : List St := (inpw_205.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_205 : checkNode 48330181485 8598323532 39731857953 0xfffffffffffffff 8521760 8788065 8 [(0xb40b6d,7),(0x34034034d,7),(0xb00b00b2c,7),(0xb40000b6d,7)] inpw_205 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_205 : (rs_205).all (fn_205 8 1) = true := by decide +kernel
lemma sub_205 : SubRefute 48330181485 8 1 :=
  prove_submat chk_205 (ball_cons sub_70 (ball_cons sub_110 (ball_cons sub_139 (ball_cons sub_143 (ball_nil))))) ok_205
def inpw_206 : List W := mkInpw 48330362925 8598327308 [(0x34000d00d,6),(0xb00b0002c,6),(0xb6d02d,6),(0xa40a69029,6)]
abbrev fn_206 (k nu : ℕ) (s : St) : Bool := !noptF 48330362925 8598327308 39732035617 0x7fffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_206 : List St := (inpw_206.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_206 : checkNode 48330362925 8598327308 39732035617 0x7fffffffffffff 8521760 8788065 7 [(0x34000d00d,6),(0xb00b0002c,6),(0xb6d02d,6),(0xa40a69029,6)] inpw_206 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_206 : (rs_206).all (fn_206 7 1) = true := by decide +kernel
lemma sub_206 : SubRefute 48330362925 7 1 :=
  prove_submat chk_206 (ball_cons sub_38 (ball_cons sub_52 (ball_cons sub_71 (ball_cons sub_133 (ball_nil))))) ok_206
def inpw_207 : List W := mkInpw 49073359725 9210691916 [(0x2d000b6d,7),(0x34d00034d,7),(0xa69000a69,7),(0xb2c000b2c,7)]
abbrev fn_207 (k nu : ℕ) (s : St) : Bool := !noptF 49073359725 9210691916 39862667809 0xffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_207 : List St := (inpw_207.sublists.filter (okRoot 0xffffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_207 : checkNode 49073359725 9210691916 39862667809 0xffffffffffffffff 8521760 8788065 8 [(0x2d000b6d,7),(0x34d00034d,7),(0xa69000a69,7),(0xb2c000b2c,7)] inpw_207 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_207 : (rs_207).all (fn_207 8 1) = true := by decide +kernel
lemma sub_207 : SubRefute 49073359725 8 1 :=
  prove_submat chk_207 (ball_cons sub_104 (ball_cons sub_111 (ball_cons sub_134 (ball_cons sub_140 (ball_nil))))) ok_207
def inpw_208 : List W := mkInpw 49073541165 9210695692 [(0x34d00d00d,8)]
abbrev fn_208 (k nu : ℕ) (s : St) : Bool := !noptF 49073541165 9210695692 39862845473 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_208 : List St := (inpw_208.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_208 : checkNode 49073541165 9210695692 39862845473 0x7fffffffffffffff 32 32 8 [(0x34d00d00d,8)] inpw_208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_208 : (rs_208).all (fn_208 8 1) = true := by decide +kernel
lemma sub_208 : SubRefute 49073541165 8 1 :=
  prove_submat chk_208 (ball_cons sub_112 (ball_nil)) ok_208
def inpw_209 : List W := mkInpw 49085153325 9219080204 [(0xb2cb0002c,8)]
abbrev fn_209 (k nu : ℕ) (s : St) : Bool := !noptF 49085153325 9219080204 39866073121 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_209 : List St := (inpw_209.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_209 : checkNode 49085153325 9219080204 39866073121 0x7fffffffffffffff 32 32 8 [(0xb2cb0002c,8)] inpw_209 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_209 : (rs_209).all (fn_209 8 1) = true := by decide +kernel
lemma sub_209 : SubRefute 49085153325 8 1 :=
  prove_submat chk_209 (ball_cons sub_142 (ball_nil)) ok_209
def inpw_210 : List W := mkInpw 49085337600 9219084288 [(0xa69a69000,7)]
abbrev fn_210 (k nu : ℕ) (s : St) : Bool := !noptF 49085337600 9219084288 39866253312 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_210 : List St := (inpw_210.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_210 : checkNode 49085337600 9219084288 39866253312 0xfffffffffffffff 32 32 7 [(0xa69a69000,7)] inpw_210 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_210 : (rs_210).all (fn_210 7 1) = true := by decide +kernel
lemma sub_210 : SubRefute 49085337600 7 1 :=
  prove_submat chk_210 (ball_cons sub_137 (ball_nil)) ok_210
def inpw_211 : List W := mkInpw 50164064302 9193922572 [(0x2e02e02e,7),(0x38e00e00e,7),(0xb2c02c02c,7),(0xbae00002e,7)]
abbrev fn_211 (k nu : ℕ) (s : St) : Bool := !noptF 50164064302 9193922572 40970141730 0xfffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_211 : List St := (inpw_211.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_211 : checkNode 50164064302 9193922572 40970141730 0xfffffffffffffff 8521760 8788065 8 [(0x2e02e02e,7),(0x38e00e00e,7),(0xb2c02c02c,7),(0xbae00002e,7)] inpw_211 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_211 : (rs_211).all (fn_211 8 1) = true := by decide +kernel
lemma sub_211 : SubRefute 50164064302 8 1 :=
  prove_submat chk_211 (ball_cons sub_107 (ball_cons sub_114 (ball_cons sub_141 (ball_cons sub_144 (ball_nil))))) ok_211
def inpw_212 : List W := mkInpw 64440241980 8602517772 [(0xf00f3c,7)]
abbrev fn_212 (k nu : ℕ) (s : St) : Bool := !noptF 64440241980 8602517772 55837724208 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_212 : List St := (inpw_212.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_212 : checkNode 64440241980 8602517772 55837724208 0xfffffffffffffff 32 32 7 [(0xf00f3c,7)] inpw_212 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_212 : (rs_212).all (fn_212 7 1) = true := by decide +kernel
lemma sub_212 : SubRefute 64440241980 7 1 :=
  prove_submat chk_212 (ball_cons sub_72 (ball_nil)) ok_212
def inpw_213 : List W := mkInpw 1073737728 901787648 [(0x1f7df000,8)]
abbrev fn_213 (k nu : ℕ) (s : St) : Bool := !noptF 1073737728 901787648 171950080 0xffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_213 : List St := (inpw_213.sublists.filter (okRoot 0xffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_213 : checkNode 1073737728 901787648 171950080 0xffffffffffffffffffff 32 32 8 [(0x1f7df000,8)] inpw_213 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_213 : (rs_213).all (fn_213 8 1) = true := by decide +kernel
lemma sub_213 : SubRefute 1073737728 8 1 :=
  prove_submat chk_213 (ball_cons sub_151 (ball_nil)) ok_213
def inpw_214 : List W := mkInpw 30541989660 8929673484 [(0x71c70001c,8)]
abbrev fn_214 (k nu : ℕ) (s : St) : Bool := !noptF 30541989660 8929673484 21612316176 0x1fffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_214 : List St := (inpw_214.sublists.filter (okRoot 0x1fffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_214 : checkNode 30541989660 8929673484 21612316176 0x1fffffffffffffffffff 32 32 8 [(0x71c70001c,8)] inpw_214 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_214 : (rs_214).all (fn_214 8 1) = true := by decide +kernel
lemma sub_214 : SubRefute 30541989660 8 1 :=
  prove_submat chk_214 (ball_cons sub_128 (ball_nil)) ok_214
def inpw_215 : List W := mkInpw 47994555180 9202303244 [(0xb2cb0002c,8)]
abbrev fn_215 (k nu : ℕ) (s : St) : Bool := !noptF 47994555180 9202303244 38792251936 0x1fffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_215 : List St := (inpw_215.sublists.filter (okRoot 0x1fffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_215 : checkNode 47994555180 9202303244 38792251936 0x1fffffffffffffffffff 32 32 8 [(0xb2cb0002c,8)] inpw_215 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_215 : (rs_215).all (fn_215 8 1) = true := by decide +kernel
lemma sub_215 : SubRefute 47994555180 8 1 :=
  prove_submat chk_215 (ball_cons sub_142 (ball_nil)) ok_215
def inpw_216 : List W := mkInpw 8255455 4206924 [(0x5d75d7,9)]
abbrev fn_216 (k nu : ℕ) (s : St) : Bool := !noptF 8255455 4206924 4048531 0x7ffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_216 : List St := (inpw_216.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_216 : checkNode 8255455 4206924 4048531 0x7ffffffffffffffffffffff 32 32 9 [(0x5d75d7,9)] inpw_216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_216 : (rs_216).all (fn_216 9 1) = true := by decide +kernel
lemma sub_216 : SubRefute 8255455 9 1 :=
  prove_submat chk_216 (ball_cons sub_164 (ball_nil)) ok_216
def inpw_217 : List W := mkInpw 12516335 8401228 [(0x9e79e7,9)]
abbrev fn_217 (k nu : ℕ) (s : St) : Bool := !noptF 12516335 8401228 4115107 0x7ffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_217 : List St := (inpw_217.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_217 : checkNode 12516335 8401228 4115107 0x7ffffffffffffffffffffff 32 32 9 [(0x9e79e7,9)] inpw_217 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_217 : (rs_217).all (fn_217 9 1) = true := by decide +kernel
lemma sub_217 : SubRefute 12516335 9 1 :=
  prove_submat chk_217 (ball_cons sub_167 (ball_nil)) ok_217
def inpw_218 : List W := mkInpw 14646775 12595524 [(0x5d75d7,9),(0x9e79e7,9),(0xdf7dc0,8),(0xd75d75,8)]
abbrev fn_218 (k nu : ℕ) (s : St) : Bool := !noptF 14646775 12595524 2051251 0x7ffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_218 : List St := (inpw_218.sublists.filter (okRoot 0x7ffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_218 : checkNode 14646775 12595524 2051251 0x7ffffffffffffffffffffff 8521760 8788000 9 [(0x5d75d7,9),(0x9e79e7,9),(0xdf7dc0,8),(0xd75d75,8)] inpw_218 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_218 : (rs_218).all (fn_218 9 1) = true := by decide +kernel
lemma sub_218 : SubRefute 14646775 9 1 :=
  prove_submat chk_218 (ball_cons sub_164 (ball_cons sub_167 (ball_cons sub_145 (ball_cons sub_169 (ball_nil))))) ok_218
def inpw_219 : List W := mkInpw 16244605 12587340 [(0x75d75d,9),(0xb6db6d,9),(0xf40f7d,8),(0xd75d75,8)]
abbrev fn_219 (k nu : ℕ) (s : St) : Bool := !noptF 16244605 12587340 3657265 0x7ffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_219 : List St := (inpw_219.sublists.filter (okRoot 0x7ffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_219 : checkNode 16244605 12587340 3657265 0x7ffffffffffffffffffffff 8521760 8788000 9 [(0x75d75d,9),(0xb6db6d,9),(0xf40f7d,8),(0xd75d75,8)] inpw_219 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_219 : (rs_219).all (fn_219 9 1) = true := by decide +kernel
lemma sub_219 : SubRefute 16244605 9 1 :=
  prove_submat chk_219 (ball_cons sub_165 (ball_cons sub_168 (ball_cons sub_146 (ball_cons sub_169 (ball_nil))))) ok_219
def inpw_220 : List W := mkInpw 16510910 12591372 [(0x79e79e,8)]
abbrev fn_220 (k nu : ℕ) (s : St) : Bool := !noptF 16510910 12591372 3919538 0xfffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_220 : List St := (inpw_220.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_220 : checkNode 16510910 12591372 3919538 0xfffffffffffffffffffff 32 32 8 [(0x79e79e,8)] inpw_220 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_220 : (rs_220).all (fn_220 8 1) = true := by decide +kernel
lemma sub_220 : SubRefute 16510910 8 1 :=
  prove_submat chk_220 (ball_cons sub_166 (ball_nil)) ok_220
def inpw_221 : List W := mkInpw 255652815 83898700 [(0xf3cf,8)]
abbrev fn_221 (k nu : ℕ) (s : St) : Bool := !noptF 255652815 83898700 171754115 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_221 : List St := (inpw_221.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_221 : checkNode 255652815 83898700 171754115 0xffffffffffffffffffffffff 32 32 8 [(0xf3cf,8)] inpw_221 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_221 : (rs_221).all (fn_221 8 1) = true := by decide +kernel
lemma sub_221 : SubRefute 255652815 8 1 :=
  prove_submat chk_221 (ball_cons sub_55 (ball_nil)) ok_221
def inpw_222 : List W := mkInpw 392000983 356528452 [(0x5d75d7,9)]
abbrev fn_222 (k nu : ℕ) (s : St) : Bool := !noptF 392000983 356528452 35472531 0x7ffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_222 : List St := (inpw_222.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_222 : checkNode 392000983 356528452 35472531 0x7ffffffffffffffffffffffff 32 32 9 [(0x5d75d7,9)] inpw_222 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_222 : (rs_222).all (fn_222 9 1) = true := by decide +kernel
lemma sub_222 : SubRefute 392000983 9 1 :=
  prove_submat chk_222 (ball_cons sub_164 (ball_nil)) ok_222
def inpw_223 : List W := mkInpw 494262109 356520268 [(0x75d75d,9)]
abbrev fn_223 (k nu : ℕ) (s : St) : Bool := !noptF 494262109 356520268 137741841 0x7ffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_223 : List St := (inpw_223.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_223 : checkNode 494262109 356520268 137741841 0x7ffffffffffffffffffffffff 32 32 9 [(0x75d75d,9)] inpw_223 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_223 : (rs_223).all (fn_223 9 1) = true := by decide +kernel
lemma sub_223 : SubRefute 494262109 9 1 :=
  prove_submat chk_223 (ball_cons sub_165 (ball_nil)) ok_223
def inpw_224 : List W := mkInpw 520222687 352334156 [(0xf3cf,8),(0xf00f00f,8),(0x170175d7,8),(0x1b01b6db,8)]
abbrev fn_224 (k nu : ℕ) (s : St) : Bool := !noptF 520222687 352334156 167888531 0x7ffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_224 : List St := (inpw_224.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788065 9)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_224 : checkNode 520222687 352334156 167888531 0x7ffffffffffffffffffffffff 8521760 8788065 9 [(0xf3cf,8),(0xf00f00f,8),(0x170175d7,8),(0x1b01b6db,8)] inpw_224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_224 : (rs_224).all (fn_224 9 1) = true := by decide +kernel
lemma sub_224 : SubRefute 520222687 9 1 :=
  prove_submat chk_224 (ball_cons sub_55 (ball_cons sub_75 (ball_cons sub_170 (ball_cons sub_172 (ball_nil))))) ok_224
def inpw_225 : List W := mkInpw 528222175 356516172 [(0x1f7c001f,8)]
abbrev fn_225 (k nu : ℕ) (s : St) : Bool := !noptF 528222175 356516172 171706003 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_225 : List St := (inpw_225.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_225 : checkNode 528222175 356516172 171706003 0xffffffffffffffffffffffff 32 32 8 [(0x1f7c001f,8)] inpw_225 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_225 : (rs_225).all (fn_225 8 1) = true := by decide +kernel
lemma sub_225 : SubRefute 528222175 8 1 :=
  prove_submat chk_225 (ball_cons sub_150 (ball_nil)) ok_225
def inpw_226 : List W := mkInpw 528347167 356528140 [(0x175d7017,9)]
abbrev fn_226 (k nu : ℕ) (s : St) : Bool := !noptF 528347167 356528140 171819027 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_226 : List St := (inpw_226.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_226 : checkNode 528347167 356528140 171819027 0xffffffffffffffffffffffff 32 32 9 [(0x175d7017,9)] inpw_226 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_226 : (rs_226).all (fn_226 9 1) = true := by decide +kernel
lemma sub_226 : SubRefute 528347167 9 1 :=
  prove_submat chk_226 (ball_cons sub_171 (ball_nil)) ok_226
def inpw_227 : List W := mkInpw 528349120 356528448 [(0x1f7df000,8)]
abbrev fn_227 (k nu : ℕ) (s : St) : Bool := !noptF 528349120 356528448 171820672 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_227 : List St := (inpw_227.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_227 : checkNode 528349120 356528448 171820672 0xffffffffffffffffffffffff 32 32 8 [(0x1f7df000,8)] inpw_227 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_227 : (rs_227).all (fn_227 8 1) = true := by decide +kernel
lemma sub_227 : SubRefute 528349120 8 1 :=
  prove_submat chk_227 (ball_cons sub_151 (ball_nil)) ok_227
def inpw_228 : List W := mkInpw 664697319 629158212 [(0x9e79e7,9)]
abbrev fn_228 (k nu : ℕ) (s : St) : Bool := !noptF 664697319 629158212 35539107 0x7ffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_228 : List St := (inpw_228.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_228 : checkNode 664697319 629158212 35539107 0x7ffffffffffffffffffffffff 32 32 9 [(0x9e79e7,9)] inpw_228 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_228 : (rs_228).all (fn_228 9 1) = true := by decide +kernel
lemma sub_228 : SubRefute 664697319 9 1 :=
  prove_submat chk_228 (ball_cons sub_167 (ball_nil)) ok_228
def inpw_229 : List W := mkInpw 766958445 629150028 [(0xb6db6d,9)]
abbrev fn_229 (k nu : ℕ) (s : St) : Bool := !noptF 766958445 629150028 137808417 0x7ffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_229 : List St := (inpw_229.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_229 : checkNode 766958445 629150028 137808417 0x7ffffffffffffffffffffffff 32 32 9 [(0xb6db6d,9)] inpw_229 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_229 : (rs_229).all (fn_229 9 1) = true := by decide +kernel
lemma sub_229 : SubRefute 766958445 9 1 :=
  prove_submat chk_229 (ball_cons sub_168 (ball_nil)) ok_229
def inpw_230 : List W := mkInpw 788724719 620769612 [(0xf3cf,8),(0xf00f00f,8),(0x270279e7,8),(0x2b02baeb,8)]
abbrev fn_230 (k nu : ℕ) (s : St) : Bool := !noptF 788724719 620769612 167955107 0x7ffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_230 : List St := (inpw_230.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788065 9)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_230 : checkNode 788724719 620769612 167955107 0x7ffffffffffffffffffffffff 8521760 8788065 9 [(0xf3cf,8),(0xf00f00f,8),(0x270279e7,8),(0x2b02baeb,8)] inpw_230 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_230 : (rs_230).all (fn_230 9 1) = true := by decide +kernel
lemma sub_230 : SubRefute 788724719 9 1 :=
  prove_submat chk_230 (ball_cons sub_55 (ball_cons sub_75 (ball_cons sub_179 (ball_cons sub_181 (ball_nil))))) ok_230
def inpw_231 : List W := mkInpw 800852975 629145932 [(0x2fbc002f,8)]
abbrev fn_231 (k nu : ℕ) (s : St) : Bool := !noptF 800852975 629145932 171707043 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_231 : List St := (inpw_231.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_231 : checkNode 800852975 629145932 171707043 0xffffffffffffffffffffffff 32 32 8 [(0x2fbc002f,8)] inpw_231 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_231 : (rs_231).all (fn_231 8 1) = true := by decide +kernel
lemma sub_231 : SubRefute 800852975 8 1 :=
  prove_submat chk_231 (ball_cons sub_154 (ball_nil)) ok_231
def inpw_232 : List W := mkInpw 801042479 629157900 [(0x279e7027,9)]
abbrev fn_232 (k nu : ℕ) (s : St) : Bool := !noptF 801042479 629157900 171884579 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_232 : List St := (inpw_232.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_232 : checkNode 801042479 629157900 171884579 0xffffffffffffffffffffffff 32 32 9 [(0x279e7027,9)] inpw_232 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_232 : (rs_232).all (fn_232 9 1) = true := by decide +kernel
lemma sub_232 : SubRefute 801042479 9 1 :=
  prove_submat chk_232 (ball_cons sub_180 (ball_nil)) ok_232
def inpw_233 : List W := mkInpw 801045440 629158208 [(0x2fbef000,8)]
abbrev fn_233 (k nu : ℕ) (s : St) : Bool := !noptF 801045440 629158208 171887232 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_233 : List St := (inpw_233.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_233 : checkNode 801045440 629158208 171887232 0xffffffffffffffffffffffff 32 32 8 [(0x2fbef000,8)] inpw_233 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_233 : (rs_233).all (fn_233 8 1) = true := by decide +kernel
lemma sub_233 : SubRefute 801045440 8 1 :=
  prove_submat chk_233 (ball_cons sub_155 (ball_nil)) ok_233
def inpw_234 : List W := mkInpw 937390135 901787652 [(0x175d7017,9),(0x279e7027,9),(0x37df7000,8),(0x33cf3033,8)]
abbrev fn_234 (k nu : ℕ) (s : St) : Bool := !noptF 937390135 901787652 35602483 0x7ffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_234 : List St := (inpw_234.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_234 : checkNode 937390135 901787652 35602483 0x7ffffffffffffffffffffffff 8521760 8788000 9 [(0x175d7017,9),(0x279e7027,9),(0x37df7000,8),(0x33cf3033,8)] inpw_234 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_234 : (rs_234).all (fn_234 9 1) = true := by decide +kernel
lemma sub_234 : SubRefute 937390135 9 1 :=
  prove_submat chk_234 (ball_cons sub_171 (ball_cons sub_180 (ball_cons sub_156 (ball_cons sub_186 (ball_nil))))) ok_234
def inpw_235 : List W := mkInpw 937393600 901787968 [(0xdf7dc0,8)]
abbrev fn_235 (k nu : ℕ) (s : St) : Bool := !noptF 937393600 901787968 35605632 0xfffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_235 : List St := (inpw_235.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_235 : checkNode 937393600 901787968 35605632 0xfffffffffffffffffffffffff 32 32 8 [(0xdf7dc0,8)] inpw_235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_235 : (rs_235).all (fn_235 8 1) = true := by decide +kernel
lemma sub_235 : SubRefute 937393600 8 1 :=
  prove_submat chk_235 (ball_cons sub_145 (ball_nil)) ok_235
def inpw_236 : List W := mkInpw 1022611260 884998412 [(0x1c71c71c,8)]
abbrev fn_236 (k nu : ℕ) (s : St) : Bool := !noptF 1022611260 884998412 137612848 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_236 : List St := (inpw_236.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_236 : checkNode 1022611260 884998412 137612848 0xffffffffffffffffffffffff 32 32 8 [(0x1c71c71c,8)] inpw_236 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_236 : (rs_236).all (fn_236 8 1) = true := by decide +kernel
lemma sub_236 : SubRefute 1022611260 8 1 :=
  prove_submat chk_236 (ball_cons sub_149 (ball_nil)) ok_236
def inpw_237 : List W := mkInpw 1039650877 901779468 [(0x1d75d01d,9),(0x2db6d02d,9),(0x3df4003d,8),(0x3cf3c03c,8)]
abbrev fn_237 (k nu : ℕ) (s : St) : Bool := !noptF 1039650877 901779468 137871409 0x7ffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_237 : List St := (inpw_237.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_237 : checkNode 1039650877 901779468 137871409 0x7ffffffffffffffffffffffff 8521760 8788000 9 [(0x1d75d01d,9),(0x2db6d02d,9),(0x3df4003d,8),(0x3cf3c03c,8)] inpw_237 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_237 : (rs_237).all (fn_237 9 1) = true := by decide +kernel
lemma sub_237 : SubRefute 1039650877 9 1 :=
  prove_submat chk_237 (ball_cons sub_175 (ball_cons sub_183 (ball_cons sub_157 (ball_cons sub_187 (ball_nil))))) ok_237
def inpw_238 : List W := mkInpw 16357848015 8673833292 [(0x3c000f3cf,9),(0x3cf00f00f,9),(0xf3cf,8),(0xf00f00f,8)]
abbrev fn_238 (k nu : ℕ) (s : St) : Bool := !noptF 16357848015 8673833292 7684014723 0x7ffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_238 : List St := (inpw_238.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_238 : checkNode 16357848015 8673833292 7684014723 0x7ffffffffffffffffffffffff 8521760 8788000 9 [(0x3c000f3cf,9),(0x3cf00f00f,9),(0xf3cf,8),(0xf00f00f,8)] inpw_238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_238 : (rs_238).all (fn_238 9 1) = true := by decide +kernel
lemma sub_238 : SubRefute 16357848015 9 1 :=
  prove_submat chk_238 (ball_cons sub_188 (ball_cons sub_189 (ball_cons sub_55 (ball_cons sub_75 (ball_nil))))) ok_238
def inpw_239 : List W := mkInpw 25082033623 352334148 [(0x170175d7,8)]
abbrev fn_239 (k nu : ℕ) (s : St) : Bool := !noptF 25082033623 352334148 24729699475 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_239 : List St := (inpw_239.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_239 : checkNode 25082033623 352334148 24729699475 0xffffffffffffffffffffffff 32 32 8 [(0x170175d7,8)] inpw_239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_239 : (rs_239).all (fn_239 8 1) = true := by decide +kernel
lemma sub_239 : SubRefute 25082033623 8 1 :=
  prove_submat chk_239 (ball_cons sub_170 (ball_nil)) ok_239
def inpw_240 : List W := mkInpw 25088062912 356528448 [(0x4d34d34c0,8)]
abbrev fn_240 (k nu : ℕ) (s : St) : Bool := !noptF 25088062912 356528448 24731534464 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_240 : List St := (inpw_240.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_240 : checkNode 25088062912 356528448 24731534464 0xffffffffffffffffffffffff 32 32 8 [(0x4d34d34c0,8)] inpw_240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_240 : (rs_240).all (fn_240 8 1) = true := by decide +kernel
lemma sub_240 : SubRefute 25088062912 8 1 :=
  prove_submat chk_240 (ball_cons sub_158 (ball_nil)) ok_240
def inpw_241 : List W := mkInpw 29444126427 8875159624 [(0x1b01b6db,8)]
abbrev fn_241 (k nu : ℕ) (s : St) : Bool := !noptF 29444126427 8875159624 20568966803 0x7ffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_241 : List St := (inpw_241.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_241 : checkNode 29444126427 8875159624 20568966803 0x7ffffffffffffffffffffff 32 32 8 [(0x1b01b6db,8)] inpw_241 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_241 : (rs_241).all (fn_241 8 1) = true := by decide +kernel
lemma sub_241 : SubRefute 29444126427 8 1 :=
  prove_submat chk_241 (ball_cons sub_172 (ball_nil)) ok_241
def inpw_242 : List W := mkInpw 29451202587 8879353864 [(0x1b6db01b,9),(0x6db6db000,9),(0x659659019,8),(0x6db01b01b,8)]
abbrev fn_242 (k nu : ℕ) (s : St) : Bool := !noptF 29451202587 8879353864 20571848723 0x7ffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_242 : List St := (inpw_242.sublists.filter (okRoot 0x7ffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_242 : checkNode 29451202587 8879353864 20571848723 0x7ffffffffffffffffffffff 8521760 8788000 9 [(0x1b6db01b,9),(0x6db6db000,9),(0x659659019,8),(0x6db01b01b,8)] inpw_242 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_242 : (rs_242).all (fn_242 9 1) = true := by decide +kernel
lemma sub_242 : SubRefute 29451202587 9 1 :=
  prove_submat chk_242 (ball_cons sub_173 (ball_cons sub_193 (ball_cons sub_159 (ball_cons sub_192 (ball_nil))))) ok_242
def inpw_243 : List W := mkInpw 31146235741 8594133324 [(0x75d75d,9)]
abbrev fn_243 (k nu : ℕ) (s : St) : Bool := !noptF 31146235741 8594133324 22552102417 0x7ffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_243 : List St := (inpw_243.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_243 : checkNode 31146235741 8594133324 22552102417 0x7ffffffffffffffffffffff 32 32 9 [(0x75d75d,9)] inpw_243 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_243 : (rs_243).all (fn_243 9 1) = true := by decide +kernel
lemma sub_243 : SubRefute 31146235741 9 1 :=
  prove_submat chk_243 (ball_cons sub_165 (ball_nil)) ok_243
def inpw_244 : List W := mkInpw 31625172829 8942260556 [(0x75d00075d,9)]
abbrev fn_244 (k nu : ℕ) (s : St) : Bool := !noptF 31625172829 8942260556 22682912273 0x7ffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_244 : List St := (inpw_244.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_244 : checkNode 31625172829 8942260556 22682912273 0x7ffffffffffffffffffffffff 32 32 9 [(0x75d00075d,9)] inpw_244 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_244 : (rs_244).all (fn_244 9 1) = true := by decide +kernel
lemma sub_244 : SubRefute 31625172829 9 1 :=
  prove_submat chk_244 (ball_cons sub_196 (ball_nil)) ok_244
def inpw_245 : List W := mkInpw 31632773149 8946454540 [(0x1d75d01d,9),(0x75d01d01d,9),(0x75d74001d,9),(0x34d00d00d,8),(0x71c70001c,8),(0x659659019,8),(0x74075d01d,8),(0x75d75d000,8),(0xd34d00d,7),(0x19659019,7),(0x1c71c01c,7),(0x1d01d01d,7),(0x1d74001d,7),(0x34d34000d,7),(0x659019019,7),(0x659640019,7),(0x659659000,7),(0x71c01c01c,7)]
abbrev fn_245 (k nu : ℕ) (s : St) : Bool := !noptF 31632773149 8946454540 22686318609 0xffffffffffffffffffffffff 164834820905867543762872899340320 k nu s.ls s.pz s.ws
abbrev rs_245 : List St := (inpw_245.sublists.filter (okRoot 0xffffffffffffffffffffffff 164834820905867543762872899340320 180288085365792625986174376876129 10)).map (fun l => ⟨0, Nat.sub 180288085365792625986174376876129 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_245 : checkNode 31632773149 8946454540 22686318609 0xffffffffffffffffffffffff 164834820905867543762872899340320 180288085365792625986174376876129 10 [(0x1d75d01d,9),(0x75d01d01d,9),(0x75d74001d,9),(0x34d00d00d,8),(0x71c70001c,8),(0x659659019,8),(0x74075d01d,8),(0x75d75d000,8),(0xd34d00d,7),(0x19659019,7),(0x1c71c01c,7),(0x1d01d01d,7),(0x1d74001d,7),(0x34d34000d,7),(0x659019019,7),(0x659640019,7),(0x659659000,7),(0x71c01c01c,7)] inpw_245 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_245_p0 : ((rs_245).take 15).all (fn_245 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_245_p1 : (((rs_245).drop 15).take 14).all (fn_245 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_245_p2 : ((rs_245).drop 29).all (fn_245 10 1) = true := by decide +kernel
lemma ok_245 : (rs_245).all (fn_245 10 1) = true :=
  all_first rs_245 (fn_245 10 1) 15 ok_245_p0 (all_next rs_245 (fn_245 10 1) 15 14 ok_245_p1 (ok_245_p2))
lemma sub_245 : SubRefute 31632773149 10 1 :=
  prove_submat chk_245 (ball_cons sub_175 (ball_cons sub_197 (ball_cons sub_198 (ball_cons sub_112 (ball_cons sub_128 (ball_cons sub_159 (ball_cons sub_195 (ball_cons sub_199 (ball_cons sub_74 (ball_cons sub_83 (ball_cons sub_87 (ball_cons sub_89 (ball_cons sub_90 (ball_cons sub_113 (ball_cons sub_120 (ball_cons sub_121 (ball_cons sub_122 (ball_cons sub_127 (ball_nil))))))))))))))))))) ok_245
def inpw_246 : List W := mkInpw 31632774976 8946454848 [(0x1d75d740,8)]
abbrev fn_246 (k nu : ℕ) (s : St) : Bool := !noptF 31632774976 8946454848 22686320128 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_246 : List St := (inpw_246.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_246 : checkNode 31632774976 8946454848 22686320128 0xffffffffffffffffffffffff 32 32 8 [(0x1d75d740,8)] inpw_246 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_246 : (rs_246).all (fn_246 8 1) = true := by decide +kernel
lemma sub_246 : SubRefute 31632774976 8 1 :=
  prove_submat chk_246 (ball_cons sub_176 (ball_nil)) ok_246
def inpw_247 : List W := mkInpw 32220243870 8594137356 [(0x79e79e,8)]
abbrev fn_247 (k nu : ℕ) (s : St) : Bool := !noptF 32220243870 8594137356 23626106514 0xfffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_247 : List St := (inpw_247.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_247 : checkNode 32220243870 8594137356 23626106514 0xfffffffffffffffffffff 32 32 8 [(0x79e79e,8)] inpw_247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_247 : (rs_247).all (fn_247 8 1) = true := by decide +kernel
lemma sub_247 : SubRefute 32220243870 8 1 :=
  prove_submat chk_247 (ball_cons sub_166 (ball_nil)) ok_247
def inpw_248 : List W := mkInpw 32723437470 8929673484 [(0x71c70001c,8)]
abbrev fn_248 (k nu : ℕ) (s : St) : Bool := !noptF 32723437470 8929673484 23793763986 0x7ffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_248 : List St := (inpw_248.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_248 : checkNode 32723437470 8929673484 23793763986 0x7ffffffffffffffffffffff 32 32 8 [(0x71c70001c,8)] inpw_248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_248 : (rs_248).all (fn_248 8 1) = true := by decide +kernel
lemma sub_248 : SubRefute 32723437470 8 1 :=
  prove_submat chk_248 (ball_cons sub_128 (ball_nil)) ok_248
def inpw_249 : List W := mkInpw 32723558430 8929681420 [(0x1e79e01e,9)]
abbrev fn_249 (k nu : ℕ) (s : St) : Bool := !noptF 32723558430 8929681420 23793877010 0x7ffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_249 : List St := (inpw_249.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_249 : checkNode 32723558430 8929681420 23793877010 0x7ffffffffffffffffffffff 32 32 9 [(0x1e79e01e,9)] inpw_249 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_249 : (rs_249).all (fn_249 9 1) = true := by decide +kernel
lemma sub_249 : SubRefute 32723558430 9 1 :=
  prove_submat chk_249 (ball_cons sub_178 (ball_nil)) ok_249
def inpw_250 : List W := mkInpw 32723560320 8929681664 [(0x79e01e780,8)]
abbrev fn_250 (k nu : ℕ) (s : St) : Bool := !noptF 32723560320 8929681664 23793878656 0xfffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_250 : List St := (inpw_250.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_250 : checkNode 32723560320 8929681664 23793878656 0xfffffffffffffffffffff 32 32 8 [(0x79e01e780,8)] inpw_250 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_250 : (rs_250).all (fn_250 8 1) = true := by decide +kernel
lemma sub_250 : SubRefute 32723560320 8 1 :=
  prove_submat chk_250 (ball_cons sub_201 (ball_nil)) ok_250
def inpw_251 : List W := mkInpw 33294251968 8594141504 [(0x6c06db6c0,8)]
abbrev fn_251 (k nu : ℕ) (s : St) : Bool := !noptF 33294251968 8594141504 24700110464 0xfffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_251 : List St := (inpw_251.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_251 : checkNode 33294251968 8594141504 24700110464 0xfffffffffffffffffffff 32 32 8 [(0x6c06db6c0,8)] inpw_251 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_251 : (rs_251).all (fn_251 8 1) = true := by decide +kernel
lemma sub_251 : SubRefute 33294251968 8 1 :=
  prove_submat chk_251 (ball_cons sub_191 (ball_nil)) ok_251
def inpw_252 : List W := mkInpw 33806217247 8942268428 [(0x3cf00f00f,9)]
abbrev fn_252 (k nu : ℕ) (s : St) : Bool := !noptF 33806217247 8942268428 24863948819 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_252 : List St := (inpw_252.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_252 : checkNode 33806217247 8942268428 24863948819 0xffffffffffffffffffffffff 32 32 9 [(0x3cf00f00f,9)] inpw_252 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_252 : (rs_252).all (fn_252 9 1) = true := by decide +kernel
lemma sub_252 : SubRefute 33806217247 9 1 :=
  prove_submat chk_252 (ball_cons sub_189 (ball_nil)) ok_252
def inpw_253 : List W := mkInpw 33806219200 8942268736 [(0x5d70175c0,8)]
abbrev fn_253 (k nu : ℕ) (s : St) : Bool := !noptF 33806219200 8942268736 24863950464 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_253 : List St := (inpw_253.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_253 : checkNode 33806219200 8942268736 24863950464 0xffffffffffffffffffffffff 32 32 8 [(0x5d70175c0,8)] inpw_253 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_253 : (rs_253).all (fn_253 8 1) = true := by decide +kernel
lemma sub_253 : SubRefute 33806219200 8 1 :=
  prove_submat chk_253 (ball_cons sub_190 (ball_nil)) ok_253
def inpw_254 : List W := mkInpw 42530404839 620769604 [(0x270279e7,8)]
abbrev fn_254 (k nu : ℕ) (s : St) : Bool := !noptF 42530404839 620769604 41909635235 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_254 : List St := (inpw_254.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_254 : checkNode 42530404839 620769604 41909635235 0xffffffffffffffffffffffff 32 32 8 [(0x270279e7,8)] inpw_254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_254 : (rs_254).all (fn_254 8 1) = true := by decide +kernel
lemma sub_254 : SubRefute 42530404839 8 1 :=
  prove_submat chk_254 (ball_cons sub_179 (ball_nil)) ok_254
def inpw_255 : List W := mkInpw 42540628416 629158208 [(0x8e38e38c0,8)]
abbrev fn_255 (k nu : ℕ) (s : St) : Bool := !noptF 42540628416 629158208 41911470208 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_255 : List St := (inpw_255.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_255 : checkNode 42540628416 629158208 41911470208 0xffffffffffffffffffffffff 32 32 8 [(0x8e38e38c0,8)] inpw_255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_255 : (rs_255).all (fn_255 8 1) = true := by decide +kernel
lemma sub_255 : SubRefute 42540628416 8 1 :=
  prove_submat chk_255 (ball_cons sub_161 (ball_nil)) ok_255
def inpw_256 : List W := mkInpw 46892497643 9143595080 [(0x2b02baeb,8)]
abbrev fn_256 (k nu : ℕ) (s : St) : Bool := !noptF 46892497643 9143595080 37748902563 0x7ffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_256 : List St := (inpw_256.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_256 : checkNode 46892497643 9143595080 37748902563 0x7ffffffffffffffffffffff 32 32 8 [(0x2b02baeb,8)] inpw_256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_256 : (rs_256).all (fn_256 8 1) = true := by decide +kernel
lemma sub_256 : SubRefute 46892497643 8 1 :=
  prove_submat chk_256 (ball_cons sub_181 (ball_nil)) ok_256
def inpw_257 : List W := mkInpw 46903767083 9151983624 [(0x2baeb02b,9),(0xaebaeb000,9),(0xa69a69029,8),(0xaeb02b02b,8)]
abbrev fn_257 (k nu : ℕ) (s : St) : Bool := !noptF 46903767083 9151983624 37751783459 0x7ffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_257 : List St := (inpw_257.sublists.filter (okRoot 0x7ffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_257 : checkNode 46903767083 9151983624 37751783459 0x7ffffffffffffffffffffff 8521760 8788000 9 [(0x2baeb02b,9),(0xaebaeb000,9),(0xa69a69029,8),(0xaeb02b02b,8)] inpw_257 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_257 : (rs_257).all (fn_257 9 1) = true := by decide +kernel
lemma sub_257 : SubRefute 46903767083 9 1 :=
  prove_submat chk_257 (ball_cons sub_182 (ball_cons sub_204 (ball_cons sub_162 (ball_cons sub_203 (ball_nil))))) ok_257
def inpw_258 : List W := mkInpw 48330365805 8598327628 [(0xb6db6d,9)]
abbrev fn_258 (k nu : ℕ) (s : St) : Bool := !noptF 48330365805 8598327628 39732038177 0x7ffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_258 : List St := (inpw_258.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_258 : checkNode 48330365805 8598327628 39732038177 0x7ffffffffffffffffffffff 32 32 9 [(0xb6db6d,9)] inpw_258 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_258 : (rs_258).all (fn_258 9 1) = true := by decide +kernel
lemma sub_258 : SubRefute 48330365805 9 1 :=
  prove_submat chk_258 (ball_cons sub_168 (ball_nil)) ok_258
def inpw_259 : List W := mkInpw 49073544045 9210696012 [(0xb6d000b6d,9)]
abbrev fn_259 (k nu : ℕ) (s : St) : Bool := !noptF 49073544045 9210696012 39862848033 0x7ffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_259 : List St := (inpw_259.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_259 : checkNode 49073544045 9210696012 39862848033 0x7ffffffffffffffffffffffff 32 32 9 [(0xb6d000b6d,9)] inpw_259 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_259 : (rs_259).all (fn_259 9 1) = true := by decide +kernel
lemma sub_259 : SubRefute 49073544045 9 1 :=
  prove_submat chk_259 (ball_cons sub_207 (ball_nil)) ok_259
def inpw_260 : List W := mkInpw 49085337645 9219084300 [(0x2db6d02d,9),(0xb6d02d02d,9),(0xb6db4002d,9),(0x34d00d00d,8),(0xb2cb0002c,8),(0xa69a69029,8),(0xb40b6d02d,8),(0xb6db6d000,8),(0xd34d00d,7),(0x29a69029,7),(0x2cb2c02c,7),(0x2d02d02d,7),(0x2db4002d,7),(0x34d34000d,7),(0xa69029029,7),(0xa69a40029,7),(0xa69a69000,7),(0xb2c02c02c,7)]
abbrev fn_260 (k nu : ℕ) (s : St) : Bool := !noptF 49085337645 9219084300 39866253345 0xffffffffffffffffffffffff 164834820905867543762872899340320 k nu s.ls s.pz s.ws
abbrev rs_260 : List St := (inpw_260.sublists.filter (okRoot 0xffffffffffffffffffffffff 164834820905867543762872899340320 180288085365792625986174376876129 10)).map (fun l => ⟨0, Nat.sub 180288085365792625986174376876129 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_260 : checkNode 49085337645 9219084300 39866253345 0xffffffffffffffffffffffff 164834820905867543762872899340320 180288085365792625986174376876129 10 [(0x2db6d02d,9),(0xb6d02d02d,9),(0xb6db4002d,9),(0x34d00d00d,8),(0xb2cb0002c,8),(0xa69a69029,8),(0xb40b6d02d,8),(0xb6db6d000,8),(0xd34d00d,7),(0x29a69029,7),(0x2cb2c02c,7),(0x2d02d02d,7),(0x2db4002d,7),(0x34d34000d,7),(0xa69029029,7),(0xa69a40029,7),(0xa69a69000,7),(0xb2c02c02c,7)] inpw_260 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_260_p0 : ((rs_260).take 15).all (fn_260 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_260_p1 : (((rs_260).drop 15).take 14).all (fn_260 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_260_p2 : ((rs_260).drop 29).all (fn_260 10 1) = true := by decide +kernel
lemma ok_260 : (rs_260).all (fn_260 10 1) = true :=
  all_first rs_260 (fn_260 10 1) 15 ok_260_p0 (all_next rs_260 (fn_260 10 1) 15 14 ok_260_p1 (ok_260_p2))
lemma sub_260 : SubRefute 49085337645 10 1 :=
  prove_submat chk_260 (ball_cons sub_183 (ball_cons sub_208 (ball_cons sub_209 (ball_cons sub_112 (ball_cons sub_142 (ball_cons sub_162 (ball_cons sub_206 (ball_cons sub_210 (ball_cons sub_74 (ball_cons sub_100 (ball_cons sub_103 (ball_cons sub_105 (ball_cons sub_106 (ball_cons sub_113 (ball_cons sub_135 (ball_cons sub_136 (ball_cons sub_137 (ball_cons sub_141 (ball_nil))))))))))))))))))) ok_260
def inpw_261 : List W := mkInpw 49085340480 9219084608 [(0x2db6db40,8)]
abbrev fn_261 (k nu : ℕ) (s : St) : Bool := !noptF 49085340480 9219084608 39866255872 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_261 : List St := (inpw_261.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_261 : checkNode 49085340480 9219084608 39866255872 0xffffffffffffffffffffffff 32 32 8 [(0x2db6db40,8)] inpw_261 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_261 : (rs_261).all (fn_261 8 1) = true := by decide +kernel
lemma sub_261 : SubRefute 49085340480 8 1 :=
  prove_submat chk_261 (ball_cons sub_184 (ball_nil)) ok_261
def inpw_262 : List W := mkInpw 50176122926 9202311180 [(0x2ebae02e,9)]
abbrev fn_262 (k nu : ℕ) (s : St) : Bool := !noptF 50176122926 9202311180 40973811746 0x7ffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_262 : List St := (inpw_262.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_262 : checkNode 50176122926 9202311180 40973811746 0x7ffffffffffffffffffffff 32 32 9 [(0x2ebae02e,9)] inpw_262 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_262 : (rs_262).all (fn_262 9 1) = true := by decide +kernel
lemma sub_262 : SubRefute 50176122926 9 1 :=
  prove_submat chk_262 (ball_cons sub_185 (ball_nil)) ok_262
def inpw_263 : List W := mkInpw 51254587439 9210703884 [(0x3cf00f00f,9)]
abbrev fn_263 (k nu : ℕ) (s : St) : Bool := !noptF 51254587439 9210703884 42043883555 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_263 : List St := (inpw_263.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_263 : checkNode 51254587439 9210703884 42043883555 0xffffffffffffffffffffffff 32 32 9 [(0x3cf00f00f,9)] inpw_263 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_263 : (rs_263).all (fn_263 9 1) = true := by decide +kernel
lemma sub_263 : SubRefute 51254587439 9 1 :=
  prove_submat chk_263 (ball_cons sub_189 (ball_nil)) ok_263
def inpw_264 : List W := mkInpw 51254590400 9210704192 [(0x9e70279c0,8)]
abbrev fn_264 (k nu : ℕ) (s : St) : Bool := !noptF 51254590400 9210704192 42043886208 0xffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_264 : List St := (inpw_264.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_264 : checkNode 51254590400 9210704192 42043886208 0xffffffffffffffffffffffff 32 32 8 [(0x9e70279c0,8)] inpw_264 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_264 : (rs_264).all (fn_264 8 1) = true := by decide +kernel
lemma sub_264 : SubRefute 51254590400 8 1 :=
  prove_submat chk_264 (ball_cons sub_202 (ball_nil)) ok_264
def inpw_265 : List W := mkInpw 65514246013 8602517836 [(0x74074075d,9),(0xb40b40b6d,9),(0xf40f7d,8),(0xf00f00f3c,8)]
abbrev fn_265 (k nu : ℕ) (s : St) : Bool := !noptF 65514246013 8602517836 56911728177 0x7ffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_265 : List St := (inpw_265.sublists.filter (okRoot 0x7ffffffffffffffffffffff 8521760 8788000 9)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_265 : checkNode 65514246013 8602517836 56911728177 0x7ffffffffffffffffffffff 8521760 8788000 9 [(0x74074075d,9),(0xb40b40b6d,9),(0xf40f7d,8),(0xf00f00f3c,8)] inpw_265 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_265 : (rs_265).all (fn_265 9 1) = true := by decide +kernel
lemma sub_265 : SubRefute 65514246013 9 1 :=
  prove_submat chk_265 (ball_cons sub_194 (ball_cons sub_205 (ball_cons sub_146 (ball_cons sub_212 (ball_nil))))) ok_265
def inpw_266 : List W := mkInpw 16777215 12595532 [(0x7df7df,10),(0xbefbef,10),(0xdf7df7,10),(0xf7df7d,10)]
abbrev fn_266 (k nu : ℕ) (s : St) : Bool := !noptF 16777215 12595532 4181683 0xffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_266 : List St := (inpw_266.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffff 8521760 8521760 10)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_266 : checkNode 16777215 12595532 4181683 0xffffffffffffffffffffffffffffffff 8521760 8521760 10 [(0x7df7df,10),(0xbefbef,10),(0xdf7df7,10),(0xf7df7d,10)] inpw_266 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_266 : (rs_266).all (fn_266 10 1) = true := by decide +kernel
lemma sub_266 : SubRefute 16777215 10 1 :=
  prove_submat chk_266 (ball_cons sub_216 (ball_cons sub_217 (ball_cons sub_218 (ball_cons sub_219 (ball_nil))))) ok_266
def inpw_267 : List W := mkInpw 1057226751 889205068 [(0x1f01f7df,10),(0x2f02fbef,10),(0xf3cf,8),(0xf00f00f,8),(0x170175d7,8),(0x1b01b6db,8),(0x1d01d75d,8),(0x1e01e79e,8)]
abbrev fn_267 (k nu : ℕ) (s : St) : Bool := !noptF 1057226751 889205068 168021683 0xfffffffffffffffffffffffffffffffffff 142971416741920 k nu s.ls s.pz s.ws
abbrev rs_267 : List St := (inpw_267.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffff 142971416741920 151907130288160 10)).map (fun l => ⟨0, Nat.sub 151907130288160 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_267 : checkNode 1057226751 889205068 168021683 0xfffffffffffffffffffffffffffffffffff 142971416741920 151907130288160 10 [(0x1f01f7df,10),(0x2f02fbef,10),(0xf3cf,8),(0xf00f00f,8),(0x170175d7,8),(0x1b01b6db,8),(0x1d01d75d,8),(0x1e01e79e,8)] inpw_267 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_267_p0 : ((rs_267).take 2).all (fn_267 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_267_p1 : ((rs_267).drop 2).all (fn_267 10 1) = true := by decide +kernel
lemma ok_267 : (rs_267).all (fn_267 10 1) = true :=
  all_first rs_267 (fn_267 10 1) 2 ok_267_p0 (ok_267_p1)
lemma sub_267 : SubRefute 1057226751 10 1 :=
  prove_submat chk_267 (ball_cons sub_224 (ball_cons sub_230 (ball_cons sub_55 (ball_cons sub_75 (ball_cons sub_170 (ball_cons sub_172 (ball_cons sub_174 (ball_cons sub_177 (ball_nil))))))))) ok_267
def inpw_268 : List W := mkInpw 1073737791 901787660 [(0x1f7df01f,10),(0x2fbef02f,10),(0x37df7037,10),(0x3df7d03d,10)]
abbrev fn_268 (k nu : ℕ) (s : St) : Bool := !noptF 1073737791 901787660 171950131 0xfffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_268 : List St := (inpw_268.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffff 8521760 8521760 10)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_268 : checkNode 1073737791 901787660 171950131 0xfffffffffffffffffffffffffffffffffff 8521760 8521760 10 [(0x1f7df01f,10),(0x2fbef02f,10),(0x37df7037,10),(0x3df7d03d,10)] inpw_268 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_268 : (rs_268).all (fn_268 10 1) = true := by decide +kernel
lemma sub_268 : SubRefute 1073737791 10 1 :=
  prove_submat chk_268 (ball_cons sub_226 (ball_cons sub_232 (ball_cons sub_234 (ball_cons sub_237 (ball_nil))))) ok_268
def inpw_269 : List W := mkInpw 1073741760 901787968 [(0x3ffff000,9)]
abbrev fn_269 (k nu : ℕ) (s : St) : Bool := !noptF 1073741760 901787968 171953792 0xfffffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_269 : List St := (inpw_269.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_269 : checkNode 1073741760 901787968 171953792 0xfffffffffffffffffffffffffffffffffff 32 32 9 [(0x3ffff000,9)] inpw_269 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_269 : (rs_269).all (fn_269 9 1) = true := by decide +kernel
lemma sub_269 : SubRefute 1073741760 9 1 :=
  prove_submat chk_269 (ball_cons sub_213 (ball_nil)) ok_269
def inpw_270 : List W := mkInpw 25088062935 356528452 [(0x175d75d7,10),(0x5d70175d7,9),(0x5d75d7,9),(0x175d7017,9),(0x5d75d75c0,9),(0x134d34d3,8),(0x15555555,8),(0x4d34d34c0,8)]
abbrev fn_270 (k nu : ℕ) (s : St) : Bool := !noptF 25088062935 356528452 24731534483 0x7fffffffffffffffffffffffffffffffff 142971416741920 k nu s.ls s.pz s.ws
abbrev rs_270 : List St := (inpw_270.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 142971416741920 151907113244768 10)).map (fun l => ⟨0, Nat.sub 151907113244768 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_270 : checkNode 25088062935 356528452 24731534483 0x7fffffffffffffffffffffffffffffffff 142971416741920 151907113244768 10 [(0x175d75d7,10),(0x5d70175d7,9),(0x5d75d7,9),(0x175d7017,9),(0x5d75d75c0,9),(0x134d34d3,8),(0x15555555,8),(0x4d34d34c0,8)] inpw_270 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_270 : (rs_270).all (fn_270 10 1) = true := by decide +kernel
lemma sub_270 : SubRefute 25088062935 10 1 :=
  prove_submat chk_270 (ball_cons sub_222 (ball_cons sub_239 (ball_cons sub_164 (ball_cons sub_171 (ball_cons sub_240 (ball_cons sub_147 (ball_cons sub_148 (ball_cons sub_158 (ball_nil))))))))) ok_270
def inpw_271 : List W := mkInpw 32723560350 8929681676 [(0x79e79e01e,10)]
abbrev fn_271 (k nu : ℕ) (s : St) : Bool := !noptF 32723560350 8929681676 23793878674 0xffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_271 : List St := (inpw_271.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_271 : checkNode 32723560350 8929681676 23793878674 0xffffffffffffffffffffffffffffffff 32 32 10 [(0x79e79e01e,10)] inpw_271 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_271 : (rs_271).all (fn_271 10 1) = true := by decide +kernel
lemma sub_271 : SubRefute 32723560350 10 1 :=
  prove_submat chk_271 (ball_cons sub_249 (ball_nil)) ok_271
def inpw_272 : List W := mkInpw 42540628455 629158212 [(0x279e79e7,10),(0x9e70279e7,9),(0x9e79e7,9),(0x279e7027,9),(0x9e79e79c0,9),(0x238e38e3,8),(0x25965965,8),(0x8e38e38c0,8)]
abbrev fn_272 (k nu : ℕ) (s : St) : Bool := !noptF 42540628455 629158212 41911470243 0x7fffffffffffffffffffffffffffffffff 142971416741920 k nu s.ls s.pz s.ws
abbrev rs_272 : List St := (inpw_272.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 142971416741920 151907113244768 10)).map (fun l => ⟨0, Nat.sub 151907113244768 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_272 : checkNode 42540628455 629158212 41911470243 0x7fffffffffffffffffffffffffffffffff 142971416741920 151907113244768 10 [(0x279e79e7,10),(0x9e70279e7,9),(0x9e79e7,9),(0x279e7027,9),(0x9e79e79c0,9),(0x238e38e3,8),(0x25965965,8),(0x8e38e38c0,8)] inpw_272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_272 : (rs_272).all (fn_272 10 1) = true := by decide +kernel
lemma sub_272 : SubRefute 42540628455 10 1 :=
  prove_submat chk_272 (ball_cons sub_228 (ball_cons sub_254 (ball_cons sub_167 (ball_cons sub_180 (ball_cons sub_255 (ball_cons sub_152 (ball_cons sub_153 (ball_cons sub_161 (ball_nil))))))))) ok_272
def inpw_273 : List W := mkInpw 50176125870 9202311436 [(0xbaebae02e,10)]
abbrev fn_273 (k nu : ℕ) (s : St) : Bool := !noptF 50176125870 9202311436 40973814434 0xffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_273 : List St := (inpw_273.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_273 : checkNode 50176125870 9202311436 40973814434 0xffffffffffffffffffffffffffffffff 32 32 10 [(0xbaebae02e,10)] inpw_273 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_273 : (rs_273).all (fn_273 10 1) = true := by decide +kernel
lemma sub_273 : SubRefute 50176125870 10 1 :=
  prove_submat chk_273 (ball_cons sub_262 (ball_nil)) ok_273
def inpw_274 : List W := mkInpw 65447120700 9474933004 [(0x71c71c71c,9)]
abbrev fn_274 (k nu : ℕ) (s : St) : Bool := !noptF 65447120700 9474933004 55972187696 0x7fffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_274 : List St := (inpw_274.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_274 : checkNode 65447120700 9474933004 55972187696 0x7fffffffffffffffffffffffffffffffff 32 32 9 [(0x71c71c71c,9)] inpw_274 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_274 : (rs_274).all (fn_274 9 1) = true := by decide +kernel
lemma sub_274 : SubRefute 65447120700 9 1 :=
  prove_submat chk_274 (ball_cons sub_214 (ball_nil)) ok_274
def inpw_275 : List W := mkInpw 67662512064 8602530112 [(0x7c07df7c0,9)]
abbrev fn_275 (k nu : ℕ) (s : St) : Bool := !noptF 67662512064 8602530112 59059981952 0x7fffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_275 : List St := (inpw_275.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_275 : checkNode 67662512064 8602530112 59059981952 0x7fffffffffffffffffffffffffffff 32 32 9 [(0x7c07df7c0,9)] inpw_275 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_275 : (rs_275).all (fn_275 9 1) = true := by decide +kernel
lemma sub_275 : SubRefute 67662512064 9 1 :=
  prove_submat chk_275 (ball_cons sub_251 (ball_nil)) ok_275
def inpw_276 : List W := mkInpw 68702961600 9479139648 [(0x7df01f7c0,9)]
abbrev fn_276 (k nu : ℕ) (s : St) : Bool := !noptF 68702961600 9479139648 59223821952 0x7fffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_276 : List St := (inpw_276.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_276 : checkNode 68702961600 9479139648 59223821952 0x7fffffffffffffffffffffffffffffffff 32 32 9 [(0x7df01f7c0,9)] inpw_276 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_276 : (rs_276).all (fn_276 9 1) = true := by decide +kernel
lemma sub_276 : SubRefute 68702961600 9 1 :=
  prove_submat chk_276 (ball_cons sub_253 (ball_nil)) ok_276
def inpw_277 : List W := mkInpw 68719472640 9491722240 [(0x6db6db000,9)]
abbrev fn_277 (k nu : ℕ) (s : St) : Bool := !noptF 68719472640 9491722240 59227750400 0x7fffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_277 : List St := (inpw_277.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_277 : checkNode 68719472640 9491722240 59227750400 0x7fffffffffffffffffffffffffffffffff 32 32 9 [(0x6db6db000,9)] inpw_277 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_277 : (rs_277).all (fn_277 9 1) = true := by decide +kernel
lemma sub_277 : SubRefute 68719472640 9 1 :=
  prove_submat chk_277 (ball_cons sub_193 (ball_nil)) ok_277
def inpw_278 : List W := mkInpw 528349151 356528460 [(0x7df7df,10),(0x175d75d7,10),(0x1d75d75d,10),(0x1f01f7df,10),(0x1f7df01f,10),(0x5d75d7,9),(0x75d75d,9),(0x175d7017,9),(0x1b6db01b,9),(0x1d75d01d,9),(0x1e79e01e,9),(0xf3cf3cf,9),(0x1f7c07df,9),(0x1f7df7c0,9),(0xf3cf,8),(0xf00f00f,8),(0x134d34d3,8),(0x15555555,8)]
abbrev fn_278 (k nu : ℕ) (s : St) : Bool := !noptF 528349151 356528460 171820691 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 k nu s.ls s.pz s.ws
abbrev rs_278 : List St := (inpw_278.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 180288085058763846405974489700449 11)).map (fun l => ⟨0, Nat.sub 180288085058763846405974489700449 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_278 : checkNode 528349151 356528460 171820691 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 180288085058763846405974489700449 11 [(0x7df7df,10),(0x175d75d7,10),(0x1d75d75d,10),(0x1f01f7df,10),(0x1f7df01f,10),(0x5d75d7,9),(0x75d75d,9),(0x175d7017,9),(0x1b6db01b,9),(0x1d75d01d,9),(0x1e79e01e,9),(0xf3cf3cf,9),(0x1f7c07df,9),(0x1f7df7c0,9),(0xf3cf,8),(0xf00f00f,8),(0x134d34d3,8),(0x15555555,8)] inpw_278 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_278_p0 : ((rs_278).take 10).all (fn_278 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_278_p1 : (((rs_278).drop 10).take 11).all (fn_278 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_278_p2 : (((rs_278).drop 21).take 10).all (fn_278 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_278_p3 : ((rs_278).drop 31).all (fn_278 11 1) = true := by decide +kernel
lemma ok_278 : (rs_278).all (fn_278 11 1) = true :=
  all_first rs_278 (fn_278 11 1) 10 ok_278_p0 (all_next rs_278 (fn_278 11 1) 10 11 ok_278_p1 (all_next rs_278 (fn_278 11 1) 21 10 ok_278_p2 (ok_278_p3)))
lemma sub_278 : SubRefute 528349151 11 1 :=
  prove_submat chk_278 (ball_cons sub_216 (ball_cons sub_222 (ball_cons sub_223 (ball_cons sub_224 (ball_cons sub_226 (ball_cons sub_164 (ball_cons sub_165 (ball_cons sub_171 (ball_cons sub_173 (ball_cons sub_175 (ball_cons sub_178 (ball_cons sub_221 (ball_cons sub_225 (ball_cons sub_227 (ball_cons sub_55 (ball_cons sub_75 (ball_cons sub_147 (ball_cons sub_148 (ball_nil))))))))))))))))))) ok_278
def inpw_279 : List W := mkInpw 801045487 629158220 [(0xbefbef,10),(0x279e79e7,10),(0x2db6db6d,10),(0x2f02fbef,10),(0x2fbef02f,10),(0x9e79e7,9),(0xb6db6d,9),(0x279e7027,9),(0x2baeb02b,9),(0x2db6d02d,9),(0x2ebae02e,9),(0xf3cf3cf,9),(0x2fbc0bef,9),(0x2fbefbc0,9),(0xf3cf,8),(0xf00f00f,8),(0x238e38e3,8),(0x25965965,8)]
abbrev fn_279 (k nu : ℕ) (s : St) : Bool := !noptF 801045487 629158220 171887267 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 k nu s.ls s.pz s.ws
abbrev rs_279 : List St := (inpw_279.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 180288085058763846405974489700449 11)).map (fun l => ⟨0, Nat.sub 180288085058763846405974489700449 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_279 : checkNode 801045487 629158220 171887267 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 180288085058763846405974489700449 11 [(0xbefbef,10),(0x279e79e7,10),(0x2db6db6d,10),(0x2f02fbef,10),(0x2fbef02f,10),(0x9e79e7,9),(0xb6db6d,9),(0x279e7027,9),(0x2baeb02b,9),(0x2db6d02d,9),(0x2ebae02e,9),(0xf3cf3cf,9),(0x2fbc0bef,9),(0x2fbefbc0,9),(0xf3cf,8),(0xf00f00f,8),(0x238e38e3,8),(0x25965965,8)] inpw_279 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_279_p0 : ((rs_279).take 10).all (fn_279 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_279_p1 : (((rs_279).drop 10).take 11).all (fn_279 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_279_p2 : (((rs_279).drop 21).take 10).all (fn_279 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_279_p3 : ((rs_279).drop 31).all (fn_279 11 1) = true := by decide +kernel
lemma ok_279 : (rs_279).all (fn_279 11 1) = true :=
  all_first rs_279 (fn_279 11 1) 10 ok_279_p0 (all_next rs_279 (fn_279 11 1) 10 11 ok_279_p1 (all_next rs_279 (fn_279 11 1) 21 10 ok_279_p2 (ok_279_p3)))
lemma sub_279 : SubRefute 801045487 11 1 :=
  prove_submat chk_279 (ball_cons sub_217 (ball_cons sub_228 (ball_cons sub_229 (ball_cons sub_230 (ball_cons sub_232 (ball_cons sub_167 (ball_cons sub_168 (ball_cons sub_180 (ball_cons sub_182 (ball_cons sub_183 (ball_cons sub_185 (ball_cons sub_221 (ball_cons sub_231 (ball_cons sub_233 (ball_cons sub_55 (ball_cons sub_75 (ball_cons sub_152 (ball_cons sub_153 (ball_nil))))))))))))))))))) ok_279
def inpw_280 : List W := mkInpw 937393655 901787972 [(0xdf7df7,10),(0x175d75d7,10),(0x279e79e7,10),(0x37df7037,10)]
abbrev fn_280 (k nu : ℕ) (s : St) : Bool := !noptF 937393655 901787972 35605683 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_280 : List St := (inpw_280.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8521760 10)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_280 : checkNode 937393655 901787972 35605683 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8521760 10 [(0xdf7df7,10),(0x175d75d7,10),(0x279e79e7,10),(0x37df7037,10)] inpw_280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_280 : (rs_280).all (fn_280 10 1) = true := by decide +kernel
lemma sub_280 : SubRefute 937393655 10 1 :=
  prove_submat chk_280 (ball_cons sub_218 (ball_cons sub_222 (ball_cons sub_228 (ball_cons sub_234 (ball_nil))))) ok_280
def inpw_281 : List W := mkInpw 1039654781 901779788 [(0xf7df7d,10),(0x1d75d75d,10),(0x2db6db6d,10),(0x3df7d03d,10)]
abbrev fn_281 (k nu : ℕ) (s : St) : Bool := !noptF 1039654781 901779788 137874993 0x3ffffffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_281 : List St := (inpw_281.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8521760 10)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_281 : checkNode 1039654781 901779788 137874993 0x3ffffffffffffffffffffffffffffffffffffff 8521760 8521760 10 [(0xf7df7d,10),(0x1d75d75d,10),(0x2db6db6d,10),(0x3df7d03d,10)] inpw_281 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_281 : (rs_281).all (fn_281 10 1) = true := by decide +kernel
lemma sub_281 : SubRefute 1039654781 10 1 :=
  prove_submat chk_281 (ball_cons sub_219 (ball_cons sub_223 (ball_cons sub_229 (ball_cons sub_237 (ball_nil))))) ok_281
def inpw_282 : List W := mkInpw 1056698302 885006604 [(0x1e79e01e,9)]
abbrev fn_282 (k nu : ℕ) (s : St) : Bool := !noptF 1056698302 885006604 171691698 0xffffffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_282 : List St := (inpw_282.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_282 : checkNode 1056698302 885006604 171691698 0xffffffffffffffffffffffffffffffffffff 32 32 9 [(0x1e79e01e,9)] inpw_282 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_282 : (rs_282).all (fn_282 9 1) = true := by decide +kernel
lemma sub_282 : SubRefute 1056698302 9 1 :=
  prove_submat chk_282 (ball_cons sub_178 (ball_nil)) ok_282
def inpw_283 : List W := mkInpw 33294251999 8594141516 [(0x7df7df,10)]
abbrev fn_283 (k nu : ℕ) (s : St) : Bool := !noptF 33294251999 8594141516 24700110483 0xffffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_283 : List St := (inpw_283.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_283 : checkNode 33294251999 8594141516 24700110483 0xffffffffffffffffffffffffffffffffff 32 32 10 [(0x7df7df,10)] inpw_283 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_283 : (rs_283).all (fn_283 10 1) = true := by decide +kernel
lemma sub_283 : SubRefute 33294251999 10 1 :=
  prove_submat chk_283 (ball_cons sub_216 (ball_nil)) ok_283
def inpw_284 : List W := mkInpw 33806219231 8942268748 [(0x1f01f7df,10),(0x3cf00f3cf,10),(0x75d01d75d,10),(0x7df01f01f,10),(0x3c000f3cf,9),(0x3cf00f00f,9),(0x75d00075d,9),(0x75d01d01d,9),(0x79e01e01e,9),(0x5d70175d7,9),(0x6db01b6db,9),(0x7df01f7c0,9),(0xf3cf,8),(0xf00f00f,8),(0x34000d34d,8),(0x34d00d00d,8),(0x71c01c71c,8),(0x170175d7,8)]
abbrev fn_284 (k nu : ℕ) (s : St) : Bool := !noptF 33806219231 8942268748 24863950483 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 k nu s.ls s.pz s.ws
abbrev rs_284 : List St := (inpw_284.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 180288085365717667792501445367905 11)).map (fun l => ⟨0, Nat.sub 180288085365717667792501445367905 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_284 : checkNode 33806219231 8942268748 24863950483 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 180288085365717667792501445367905 11 [(0x1f01f7df,10),(0x3cf00f3cf,10),(0x75d01d75d,10),(0x7df01f01f,10),(0x3c000f3cf,9),(0x3cf00f00f,9),(0x75d00075d,9),(0x75d01d01d,9),(0x79e01e01e,9),(0x5d70175d7,9),(0x6db01b6db,9),(0x7df01f7c0,9),(0xf3cf,8),(0xf00f00f,8),(0x34000d34d,8),(0x34d00d00d,8),(0x71c01c71c,8),(0x170175d7,8)] inpw_284 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_284_p0 : ((rs_284).take 3).all (fn_284 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_284_p1 : (((rs_284).drop 3).take 6).all (fn_284 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_284_p2 : (((rs_284).drop 9).take 11).all (fn_284 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_284_p3 : (((rs_284).drop 20).take 5).all (fn_284 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_284_p4 : (((rs_284).drop 25).take 8).all (fn_284 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_284_p5 : ((rs_284).drop 33).all (fn_284 11 1) = true := by decide +kernel
lemma ok_284 : (rs_284).all (fn_284 11 1) = true :=
  all_first rs_284 (fn_284 11 1) 3 ok_284_p0 (all_next rs_284 (fn_284 11 1) 3 6 ok_284_p1 (all_next rs_284 (fn_284 11 1) 9 11 ok_284_p2 (all_next rs_284 (fn_284 11 1) 20 5 ok_284_p3 (all_next rs_284 (fn_284 11 1) 25 8 ok_284_p4 (ok_284_p5)))))
lemma sub_284 : SubRefute 33806219231 11 1 :=
  prove_submat chk_284 (ball_cons sub_224 (ball_cons sub_238 (ball_cons sub_244 (ball_cons sub_252 (ball_cons sub_188 (ball_cons sub_189 (ball_cons sub_196 (ball_cons sub_197 (ball_cons sub_200 (ball_cons sub_239 (ball_cons sub_241 (ball_cons sub_253 (ball_cons sub_55 (ball_cons sub_75 (ball_cons sub_109 (ball_cons sub_112 (ball_cons sub_160 (ball_cons sub_170 (ball_nil))))))))))))))))))) ok_284
def inpw_285 : List W := mkInpw 33814343711 8946462732 [(0x75d75d01d,11),(0x1f7df01f,10),(0x6db6db01b,10),(0x79e79e01e,10),(0x7df01f01f,10),(0x175d7017,9),(0x1b6db01b,9),(0x1d75d01d,9)]
abbrev fn_285 (k nu : ℕ) (s : St) : Bool := !noptF 33814343711 8946462732 24867880979 0xffffffffffffffffffffffffffffffffffff 142971416741920 k nu s.ls s.pz s.ws
abbrev rs_285 : List St := (inpw_285.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 142971416741920 151907113244768 11)).map (fun l => ⟨0, Nat.sub 151907113244768 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_285 : checkNode 33814343711 8946462732 24867880979 0xffffffffffffffffffffffffffffffffffff 142971416741920 151907113244768 11 [(0x75d75d01d,11),(0x1f7df01f,10),(0x6db6db01b,10),(0x79e79e01e,10),(0x7df01f01f,10),(0x175d7017,9),(0x1b6db01b,9),(0x1d75d01d,9)] inpw_285 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_285_p0 : ((rs_285).take 4).all (fn_285 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_285_p1 : ((rs_285).drop 4).all (fn_285 11 1) = true := by decide +kernel
lemma ok_285 : (rs_285).all (fn_285 11 1) = true :=
  all_first rs_285 (fn_285 11 1) 4 ok_285_p0 (ok_285_p1)
lemma sub_285 : SubRefute 33814343711 11 1 :=
  prove_submat chk_285 (ball_cons sub_245 (ball_cons sub_226 (ball_cons sub_242 (ball_cons sub_249 (ball_cons sub_252 (ball_cons sub_171 (ball_cons sub_173 (ball_cons sub_175 (ball_nil))))))))) ok_285
def inpw_286 : List W := mkInpw 33814345664 8946463040 [(0x6db6db000,9),(0x1f7df7c0,9),(0x5d75d75c0,9),(0x75d75d740,9)]
abbrev fn_286 (k nu : ℕ) (s : St) : Bool := !noptF 33814345664 8946463040 24867882624 0xffffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_286 : List St := (inpw_286.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 8521760 8788065 10)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_286 : checkNode 33814345664 8946463040 24867882624 0xffffffffffffffffffffffffffffffffffff 8521760 8788065 10 [(0x6db6db000,9),(0x1f7df7c0,9),(0x5d75d75c0,9),(0x75d75d740,9)] inpw_286 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_286 : (rs_286).all (fn_286 10 1) = true := by decide +kernel
lemma sub_286 : SubRefute 33814345664 10 1 :=
  prove_submat chk_286 (ball_cons sub_193 (ball_cons sub_227 (ball_cons sub_240 (ball_cons sub_246 (ball_nil))))) ok_286
def inpw_287 : List W := mkInpw 50478382063 8598335820 [(0xbefbef,10)]
abbrev fn_287 (k nu : ℕ) (s : St) : Bool := !noptF 50478382063 8598335820 41880046243 0xffffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_287 : List St := (inpw_287.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_287 : checkNode 50478382063 8598335820 41880046243 0xffffffffffffffffffffffffffffffffff 32 32 10 [(0xbefbef,10)] inpw_287 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_287 : (rs_287).all (fn_287 10 1) = true := by decide +kernel
lemma sub_287 : SubRefute 50478382063 10 1 :=
  prove_submat chk_287 (ball_cons sub_217 (ball_nil)) ok_287
def inpw_288 : List W := mkInpw 51254590447 9210704204 [(0x2f02fbef,10),(0x3cf00f3cf,10),(0xb6d02db6d,10),(0xbef02f02f,10),(0x3c000f3cf,9),(0x3cf00f00f,9),(0xb6d000b6d,9),(0xb6d02d02d,9),(0xbae02e02e,9),(0x9e70279e7,9),(0xaeb02baeb,9),(0xbef02fbc0,9),(0xf3cf,8),(0xf00f00f,8),(0x34000d34d,8),(0x34d00d00d,8),(0xb2c02cb2c,8),(0x270279e7,8)]
abbrev fn_288 (k nu : ℕ) (s : St) : Bool := !noptF 51254590447 9210704204 42043886243 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 k nu s.ls s.pz s.ws
abbrev rs_288 : List St := (inpw_288.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 180288085365717667792501445367905 11)).map (fun l => ⟨0, Nat.sub 180288085365717667792501445367905 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_288 : checkNode 51254590447 9210704204 42043886243 0x3fffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 180288085365717667792501445367905 11 [(0x2f02fbef,10),(0x3cf00f3cf,10),(0xb6d02db6d,10),(0xbef02f02f,10),(0x3c000f3cf,9),(0x3cf00f00f,9),(0xb6d000b6d,9),(0xb6d02d02d,9),(0xbae02e02e,9),(0x9e70279e7,9),(0xaeb02baeb,9),(0xbef02fbc0,9),(0xf3cf,8),(0xf00f00f,8),(0x34000d34d,8),(0x34d00d00d,8),(0xb2c02cb2c,8),(0x270279e7,8)] inpw_288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_288_p0 : ((rs_288).take 3).all (fn_288 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_288_p1 : (((rs_288).drop 3).take 6).all (fn_288 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_288_p2 : (((rs_288).drop 9).take 11).all (fn_288 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_288_p3 : (((rs_288).drop 20).take 5).all (fn_288 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_288_p4 : (((rs_288).drop 25).take 8).all (fn_288 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_288_p5 : ((rs_288).drop 33).all (fn_288 11 1) = true := by decide +kernel
lemma ok_288 : (rs_288).all (fn_288 11 1) = true :=
  all_first rs_288 (fn_288 11 1) 3 ok_288_p0 (all_next rs_288 (fn_288 11 1) 3 6 ok_288_p1 (all_next rs_288 (fn_288 11 1) 9 11 ok_288_p2 (all_next rs_288 (fn_288 11 1) 20 5 ok_288_p3 (all_next rs_288 (fn_288 11 1) 25 8 ok_288_p4 (ok_288_p5)))))
lemma sub_288 : SubRefute 51254590447 11 1 :=
  prove_submat chk_288 (ball_cons sub_230 (ball_cons sub_238 (ball_cons sub_259 (ball_cons sub_263 (ball_cons sub_188 (ball_cons sub_189 (ball_cons sub_207 (ball_cons sub_208 (ball_cons sub_211 (ball_cons sub_254 (ball_cons sub_256 (ball_cons sub_264 (ball_cons sub_55 (ball_cons sub_75 (ball_cons sub_109 (ball_cons sub_112 (ball_cons sub_163 (ball_cons sub_179 (ball_nil))))))))))))))))))) ok_288
def inpw_289 : List W := mkInpw 51266908207 9219092492 [(0xb6db6d02d,11),(0x2fbef02f,10),(0xaebaeb02b,10),(0xbaebae02e,10),(0xbef02f02f,10),(0x279e7027,9),(0x2baeb02b,9),(0x2db6d02d,9)]
abbrev fn_289 (k nu : ℕ) (s : St) : Bool := !noptF 51266908207 9219092492 42047815715 0xffffffffffffffffffffffffffffffffffff 142971416741920 k nu s.ls s.pz s.ws
abbrev rs_289 : List St := (inpw_289.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 142971416741920 151907113244768 11)).map (fun l => ⟨0, Nat.sub 151907113244768 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_289 : checkNode 51266908207 9219092492 42047815715 0xffffffffffffffffffffffffffffffffffff 142971416741920 151907113244768 11 [(0xb6db6d02d,11),(0x2fbef02f,10),(0xaebaeb02b,10),(0xbaebae02e,10),(0xbef02f02f,10),(0x279e7027,9),(0x2baeb02b,9),(0x2db6d02d,9)] inpw_289 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_289_p0 : ((rs_289).take 4).all (fn_289 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_289_p1 : ((rs_289).drop 4).all (fn_289 11 1) = true := by decide +kernel
lemma ok_289 : (rs_289).all (fn_289 11 1) = true :=
  all_first rs_289 (fn_289 11 1) 4 ok_289_p0 (ok_289_p1)
lemma sub_289 : SubRefute 51266908207 11 1 :=
  prove_submat chk_289 (ball_cons sub_260 (ball_cons sub_232 (ball_cons sub_257 (ball_cons sub_262 (ball_cons sub_263 (ball_cons sub_180 (ball_cons sub_182 (ball_cons sub_183 (ball_nil))))))))) ok_289
def inpw_290 : List W := mkInpw 51266911168 9219092800 [(0xaebaeb000,9),(0x2fbefbc0,9),(0x9e79e79c0,9),(0xb6db6db40,9)]
abbrev fn_290 (k nu : ℕ) (s : St) : Bool := !noptF 51266911168 9219092800 42047818368 0xffffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_290 : List St := (inpw_290.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 8521760 8788065 10)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_290 : checkNode 51266911168 9219092800 42047818368 0xffffffffffffffffffffffffffffffffffff 8521760 8788065 10 [(0xaebaeb000,9),(0x2fbefbc0,9),(0x9e79e79c0,9),(0xb6db6db40,9)] inpw_290 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_290 : (rs_290).all (fn_290 10 1) = true := by decide +kernel
lemma sub_290 : SubRefute 51266911168 10 1 :=
  prove_submat chk_290 (ball_cons sub_204 (ball_cons sub_233 (ball_cons sub_255 (ball_cons sub_261 (ball_nil))))) ok_290
def inpw_291 : List W := mkInpw 59993193920 901787968 [(0x37df7dc0,9)]
abbrev fn_291 (k nu : ℕ) (s : St) : Bool := !noptF 59993193920 901787968 59091405952 0x3fffffffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_291 : List St := (inpw_291.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_291 : checkNode 59993193920 901787968 59091405952 0x3fffffffffffffffffffffffffffffffffffff 32 32 9 [(0x37df7dc0,9)] inpw_291 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_291 : (rs_291).all (fn_291 9 1) = true := by decide +kernel
lemma sub_291 : SubRefute 59993193920 9 1 :=
  prove_submat chk_291 (ball_cons sub_235 (ball_nil)) ok_291
def inpw_292 : List W := mkInpw 64356335296 9424613440 [(0x6db6db000,9)]
abbrev fn_292 (k nu : ℕ) (s : St) : Bool := !noptF 64356335296 9424613440 54931721856 0xffffffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_292 : List St := (inpw_292.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_292 : checkNode 64356335296 9424613440 54931721856 0xffffffffffffffffffffffffffffffffffff 32 32 9 [(0x6db6db000,9)] inpw_292 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_292 : (rs_292).all (fn_292 9 1) = true := by decide +kernel
lemma sub_292 : SubRefute 64356335296 9 1 :=
  prove_submat chk_292 (ball_cons sub_193 (ball_nil)) ok_292
def inpw_293 : List W := mkInpw 65514495869 8602521932 [(0xf7df7d,10),(0x74075d75d,10),(0xb40b6db6d,10),(0xf40f40f7d,10)]
abbrev fn_293 (k nu : ℕ) (s : St) : Bool := !noptF 65514495869 8602521932 56911973937 0xffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_293 : List St := (inpw_293.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 8521760 8521760 10)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_293 : checkNode 65514495869 8602521932 56911973937 0xffffffffffffffffffffffffffffffffff 8521760 8521760 10 [(0xf7df7d,10),(0x74075d75d,10),(0xb40b6db6d,10),(0xf40f40f7d,10)] inpw_293 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_293 : (rs_293).all (fn_293 10 1) = true := by decide +kernel
lemma sub_293 : SubRefute 65514495869 10 1 :=
  prove_submat chk_293 (ball_cons sub_219 (ball_cons sub_243 (ball_cons sub_258 (ball_cons sub_265 (ball_nil))))) ok_293
def inpw_294 : List W := mkInpw 66588503998 8602525964 [(0xfbefbe,9)]
abbrev fn_294 (k nu : ℕ) (s : St) : Bool := !noptF 66588503998 8602525964 57985978034 0x3fffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_294 : List St := (inpw_294.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_294 : checkNode 66588503998 8602525964 57985978034 0x3fffffffffffffffffffffffffffffff 32 32 9 [(0xfbefbe,9)] inpw_294 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_294 : (rs_294).all (fn_294 9 1) = true := by decide +kernel
lemma sub_294 : SubRefute 66588503998 9 1 :=
  prove_submat chk_294 (ball_cons sub_220 (ball_nil)) ok_294
def inpw_295 : List W := mkInpw 67628437438 9474933004 [(0x79e78079e,9)]
abbrev fn_295 (k nu : ℕ) (s : St) : Bool := !noptF 67628437438 9474933004 58153504434 0xffffffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_295 : List St := (inpw_295.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_295 : checkNode 67628437438 9474933004 58153504434 0xffffffffffffffffffffffffffffffffffff 32 32 9 [(0x79e78079e,9)] inpw_295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_295 : (rs_295).all (fn_295 9 1) = true := by decide +kernel
lemma sub_295 : SubRefute 67628437438 9 1 :=
  prove_submat chk_295 (ball_cons sub_248 (ball_nil)) ok_295
def inpw_296 : List W := mkInpw 67628691328 9474941184 [(0x79e79e780,9)]
abbrev fn_296 (k nu : ℕ) (s : St) : Bool := !noptF 67628691328 9474941184 58153750144 0xffffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_296 : List St := (inpw_296.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_296 : checkNode 67628691328 9474941184 58153750144 0xffffffffffffffffffffffffffffffffff 32 32 9 [(0x79e79e780,9)] inpw_296 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_296 : (rs_296).all (fn_296 9 1) = true := by decide +kernel
lemma sub_296 : SubRefute 67628691328 9 1 :=
  prove_submat chk_296 (ball_cons sub_250 (ball_nil)) ok_296
def inpw_297 : List W := mkInpw 1073741823 901787980 [(0x1f7df7df,12),(0x2fbefbef,12),(0xffffff,11),(0x3f03ffff,11),(0x3ffff03f,11),(0x37df7df7,11),(0x3df7df7d,11),(0x7df7df,10),(0xbefbef,10),(0xdf7df7,10),(0xf7df7d,10),(0x175d75d7,10),(0x1d75d75d,10),(0x1f01f7df,10),(0x1f7df01f,10),(0x279e79e7,10),(0x2db6db6d,10),(0x2f02fbef,10)]
abbrev fn_297 (k nu : ℕ) (s : St) : Bool := !noptF 1073741823 901787980 171953843 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 k nu s.ls s.pz s.ws
abbrev rs_297 : List St := (inpw_297.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 175136997212484265247982645286944 12)).map (fun l => ⟨0, Nat.sub 175136997212484265247982645286944 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_297 : checkNode 1073741823 901787980 171953843 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 175136997212484265247982645286944 12 [(0x1f7df7df,12),(0x2fbefbef,12),(0xffffff,11),(0x3f03ffff,11),(0x3ffff03f,11),(0x37df7df7,11),(0x3df7df7d,11),(0x7df7df,10),(0xbefbef,10),(0xdf7df7,10),(0xf7df7d,10),(0x175d75d7,10),(0x1d75d75d,10),(0x1f01f7df,10),(0x1f7df01f,10),(0x279e79e7,10),(0x2db6db6d,10),(0x2f02fbef,10)] inpw_297 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_297_p0 : ((rs_297).take 1).all (fn_297 12 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_297_p1 : (((rs_297).drop 1).take 1).all (fn_297 12 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_297_p2 : (((rs_297).drop 2).take 1).all (fn_297 12 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_297_p3 : (((rs_297).drop 3).take 1).all (fn_297 12 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_297_p4 : (((rs_297).drop 4).take 1).all (fn_297 12 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_297_p5 : ((rs_297).drop 5).all (fn_297 12 1) = true := by decide +kernel
lemma ok_297 : (rs_297).all (fn_297 12 1) = true :=
  all_first rs_297 (fn_297 12 1) 1 ok_297_p0 (all_next rs_297 (fn_297 12 1) 1 1 ok_297_p1 (all_next rs_297 (fn_297 12 1) 2 1 ok_297_p2 (all_next rs_297 (fn_297 12 1) 3 1 ok_297_p3 (all_next rs_297 (fn_297 12 1) 4 1 ok_297_p4 (ok_297_p5)))))
lemma sub_297 : SubRefute 1073741823 12 1 :=
  prove_submat chk_297 (ball_cons sub_278 (ball_cons sub_279 (ball_cons sub_266 (ball_cons sub_267 (ball_cons sub_268 (ball_cons sub_280 (ball_cons sub_281 (ball_cons sub_216 (ball_cons sub_217 (ball_cons sub_218 (ball_cons sub_219 (ball_cons sub_222 (ball_cons sub_223 (ball_cons sub_224 (ball_cons sub_226 (ball_cons sub_228 (ball_cons sub_229 (ball_cons sub_230 (ball_nil))))))))))))))))))) ok_297
def inpw_298 : List W := mkInpw 33814345695 8946463052 [(0x1f7df7df,12),(0x7df01f7df,12),(0x7df7df01f,12),(0x75d75d01d,11)]
abbrev fn_298 (k nu : ℕ) (s : St) : Bool := !noptF 33814345695 8946463052 24867882643 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_298 : List St := (inpw_298.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 12)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_298 : checkNode 33814345695 8946463052 24867882643 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 12 [(0x1f7df7df,12),(0x7df01f7df,12),(0x7df7df01f,12),(0x75d75d01d,11)] inpw_298 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_298 : (rs_298).all (fn_298 12 1) = true := by decide +kernel
lemma sub_298 : SubRefute 33814345695 12 1 :=
  prove_submat chk_298 (ball_cons sub_278 (ball_cons sub_284 (ball_cons sub_285 (ball_cons sub_245 (ball_nil))))) ok_298
def inpw_299 : List W := mkInpw 51266911215 9219092812 [(0x2fbefbef,12),(0xbef02fbef,12),(0xbefbef02f,12),(0xb6db6d02d,11)]
abbrev fn_299 (k nu : ℕ) (s : St) : Bool := !noptF 51266911215 9219092812 42047818403 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_299 : List St := (inpw_299.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 12)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_299 : checkNode 51266911215 9219092812 42047818403 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 12 [(0x2fbefbef,12),(0xbef02fbef,12),(0xbefbef02f,12),(0xb6db6d02d,11)] inpw_299 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_299 : (rs_299).all (fn_299 12 1) = true := by decide +kernel
lemma sub_299 : SubRefute 51266911215 12 1 :=
  prove_submat chk_299 (ball_cons sub_279 (ball_cons sub_288 (ball_cons sub_289 (ball_cons sub_260 (ball_nil))))) ok_299
def inpw_300 : List W := mkInpw 59993193975 901787972 [(0x5d75d75d7,11),(0x9e79e79e7,11),(0x37df7df7,11),(0xdf7df7,10),(0x175d75d7,10),(0x279e79e7,10),(0x37df7037,10),(0xdf7df7dc0,10)]
abbrev fn_300 (k nu : ℕ) (s : St) : Bool := !noptF 59993193975 901787972 59091406003 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 k nu s.ls s.pz s.ws
abbrev rs_300 : List St := (inpw_300.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 147439273510944 11)).map (fun l => ⟨0, Nat.sub 147439273510944 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_300 : checkNode 59993193975 901787972 59091406003 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 147439273510944 11 [(0x5d75d75d7,11),(0x9e79e79e7,11),(0x37df7df7,11),(0xdf7df7,10),(0x175d75d7,10),(0x279e79e7,10),(0x37df7037,10),(0xdf7df7dc0,10)] inpw_300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_300 : (rs_300).all (fn_300 11 1) = true := by decide +kernel
lemma sub_300 : SubRefute 59993193975 11 1 :=
  prove_submat chk_300 (ball_cons sub_270 (ball_cons sub_272 (ball_cons sub_280 (ball_cons sub_218 (ball_cons sub_222 (ball_cons sub_228 (ball_cons sub_234 (ball_cons sub_291 (ball_nil))))))))) ok_300
def inpw_301 : List W := mkInpw 66537906045 9491714380 [(0x75d75d01d,11),(0xb6db6d02d,11),(0x3df7df7d,11),(0xf40f7df7d,11)]
abbrev fn_301 (k nu : ℕ) (s : St) : Bool := !noptF 66537906045 9491714380 57046191665 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_301 : List St := (inpw_301.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_301 : checkNode 66537906045 9491714380 57046191665 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11 [(0x75d75d01d,11),(0xb6db6d02d,11),(0x3df7df7d,11),(0xf40f7df7d,11)] inpw_301 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_301 : (rs_301).all (fn_301 11 1) = true := by decide +kernel
lemma sub_301 : SubRefute 66537906045 11 1 :=
  prove_submat chk_301 (ball_cons sub_245 (ball_cons sub_260 (ball_cons sub_281 (ball_cons sub_293 (ball_nil))))) ok_301
def inpw_302 : List W := mkInpw 67628691390 9474941196 [(0x79e79e79e,11),(0xbaebaebae,11),(0x79e79e01e,10),(0xbaebae02e,10),(0xf3cf3cf3c,10),(0x3efbefbe,10),(0xf80fbefbe,10),(0xfbef80fbe,10),(0xfbefbef80,10),(0x1e79e01e,9),(0x2ebae02e,9),(0x79e01e01e,9),(0xbae02e02e,9),(0x71c71c71c,9),(0xb2cb2cb2c,9),(0xfbefbe,9),(0x3cf3cf3c,9),(0x78079e79e,9)]
abbrev fn_302 (k nu : ℕ) (s : St) : Bool := !noptF 67628691390 9474941196 58153750194 0xffffffffffffffffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 k nu s.ls s.pz s.ws
abbrev rs_302 : List St := (inpw_302.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 175136997212484264962109622065184 11)).map (fun l => ⟨0, Nat.sub 175136997212484264962109622065184 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_302 : checkNode 67628691390 9474941196 58153750194 0xffffffffffffffffffffffffffffffffffffffffffffffffff 164834820905867543762872899340320 175136997212484264962109622065184 11 [(0x79e79e79e,11),(0xbaebaebae,11),(0x79e79e01e,10),(0xbaebae02e,10),(0xf3cf3cf3c,10),(0x3efbefbe,10),(0xf80fbefbe,10),(0xfbef80fbe,10),(0xfbefbef80,10),(0x1e79e01e,9),(0x2ebae02e,9),(0x79e01e01e,9),(0xbae02e02e,9),(0x71c71c71c,9),(0xb2cb2cb2c,9),(0xfbefbe,9),(0x3cf3cf3c,9),(0x78079e79e,9)] inpw_302 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_302 : (rs_302).all (fn_302 11 1) = true := by decide +kernel
lemma sub_302 : SubRefute 67628691390 11 1 :=
  prove_submat chk_302 (ball_cons sub_271 (ball_cons sub_273 (ball_cons sub_249 (ball_cons sub_262 (ball_cons sub_274 (ball_cons sub_282 (ball_cons sub_294 (ball_cons sub_295 (ball_cons sub_296 (ball_cons sub_178 (ball_cons sub_185 (ball_cons sub_200 (ball_cons sub_211 (ball_cons sub_214 (ball_cons sub_215 (ball_cons sub_220 (ball_cons sub_236 (ball_cons sub_247 (ball_nil))))))))))))))))))) ok_302
def inpw_303 : List W := mkInpw 67662512127 8602530124 [(0xffffff,11),(0x7c07df7df,11),(0xbc0befbef,11),(0xf40f7df7d,11)]
abbrev fn_303 (k nu : ℕ) (s : St) : Bool := !noptF 67662512127 8602530124 59059982003 0x1fffffffffffffffffffffffffffffffffffffffffffffff 8521760 k nu s.ls s.pz s.ws
abbrev rs_303 : List St := (inpw_303.sublists.filter (okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_303 : checkNode 67662512127 8602530124 59059982003 0x1fffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11 [(0xffffff,11),(0x7c07df7df,11),(0xbc0befbef,11),(0xf40f7df7d,11)] inpw_303 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_303 : (rs_303).all (fn_303 11 1) = true := by decide +kernel
lemma sub_303 : SubRefute 67662512127 11 1 :=
  prove_submat chk_303 (ball_cons sub_266 (ball_cons sub_283 (ball_cons sub_287 (ball_cons sub_293 (ball_nil))))) ok_303
def inpw_304 : List W := mkInpw 68719476672 9491722560 [(0x7df7df7c0,11),(0xbefbefbc0,11),(0x3fffffc0,10),(0xfc0ffffc0,10),(0xfff03ffc0,10),(0xffffff000,10),(0xdf7df7dc0,10),(0xefbefbec0,10)]
abbrev fn_304 (k nu : ℕ) (s : St) : Bool := !noptF 68719476672 9491722560 59227754112 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 k nu s.ls s.pz s.ws
abbrev rs_304 : List St := (inpw_304.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 147439273515040 11)).map (fun l => ⟨0, Nat.sub 147439273515040 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_304 : checkNode 68719476672 9491722560 59227754112 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 147439273515040 11 [(0x7df7df7c0,11),(0xbefbefbc0,11),(0x3fffffc0,10),(0xfc0ffffc0,10),(0xfff03ffc0,10),(0xffffff000,10),(0xdf7df7dc0,10),(0xefbefbec0,10)] inpw_304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_304_p0 : ((rs_304).take 4).all (fn_304 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_304_p1 : ((rs_304).drop 4).all (fn_304 11 1) = true := by decide +kernel
lemma ok_304 : (rs_304).all (fn_304 11 1) = true :=
  all_first rs_304 (fn_304 11 1) 4 ok_304_p0 (ok_304_p1)
lemma sub_304 : SubRefute 68719476672 11 1 :=
  prove_submat chk_304 (ball_cons sub_286 (ball_cons sub_290 (ball_cons sub_269 (ball_cons sub_275 (ball_cons sub_276 (ball_cons sub_277 (ball_cons sub_291 (ball_cons sub_292 (ball_nil))))))))) ok_304
def inpw_305 : List W := mkInpw 68719476735 9491722572 [(0x3fffffff,13),(0x7df7df7df,13),(0xbefbefbef,13),(0x1f7df7df,12),(0x2fbefbef,12),(0x7df01f7df,12),(0x7df7df01f,12),(0xbef02fbef,12),(0xbefbef02f,12),(0xdf7df7df7,12),(0xf7df7df7d,12),(0xfbefbefbe,12),(0xfc0ffffff,12),(0xfffffffc0,12),(0x75d75d01d,11),(0xb6db6d02d,11)]
abbrev fn_305 (k nu : ℕ) (s : St) : Bool := !noptF 68719476735 9491722572 59227754163 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 40242876197721568301482641440 k nu s.ls s.pz s.ws
abbrev rs_305 : List St := (inpw_305.sublists.filter (okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 40242876197721568301482641440 42757748931299581652598392864 13)).map (fun l => ⟨0, Nat.sub 42757748931299581652598392864 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_305 : checkNode 68719476735 9491722572 59227754163 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 40242876197721568301482641440 42757748931299581652598392864 13 [(0x3fffffff,13),(0x7df7df7df,13),(0xbefbefbef,13),(0x1f7df7df,12),(0x2fbefbef,12),(0x7df01f7df,12),(0x7df7df01f,12),(0xbef02fbef,12),(0xbefbef02f,12),(0xdf7df7df7,12),(0xf7df7df7d,12),(0xfbefbefbe,12),(0xfc0ffffff,12),(0xfffffffc0,12),(0x75d75d01d,11),(0xb6db6d02d,11)] inpw_305 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_305 : (rs_305).all (fn_305 13 1) = true := by decide +kernel
lemma main_refute : SubRefute CELL_FULL 13 1 :=
  prove_submat chk_305 (ball_cons sub_297 (ball_cons sub_298 (ball_cons sub_299 (ball_cons sub_278 (ball_cons sub_279 (ball_cons sub_284 (ball_cons sub_285 (ball_cons sub_288 (ball_cons sub_289 (ball_cons sub_300 (ball_cons sub_301 (ball_cons sub_302 (ball_cons sub_303 (ball_cons sub_304 (ball_cons sub_245 (ball_cons sub_260 (ball_nil))))))))))))))))) ok_305

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (9491722572 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) hnot
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_124885__k14_aux

namespace PEqualNP.Outside.V_meta_124885__k14.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [2, 8]⟩,
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [13, 12]⟩,
      ⟨GateOp.or, [17, 7]⟩,
      ⟨GateOp.and, [18, 14]⟩,
      ⟨GateOp.and, [15, 16]⟩,
      ⟨GateOp.or, [19, 20]⟩,
      ⟨GateOp.or, [13, 9]⟩,
      ⟨GateOp.or, [12, 5]⟩,
      ⟨GateOp.and, [22, 23]⟩,
      ⟨GateOp.or, [21, 24]⟩], 25⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.V_meta_124885__k14.Wit

open PEqualNP.Outside.V_meta_124885__k14.Wit in
theorem PEqualNP.Outside.V_meta_124885__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9491722572 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9491722572 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hnot hr
  have huc : PEqualNP.Outside.V_meta_124885__k14_aux.uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold PEqualNP.Outside.V_meta_124885__k14_aux.uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [PEqualNP.Outside.V_meta_124885__k14_aux.isNotOp]
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124885__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr
