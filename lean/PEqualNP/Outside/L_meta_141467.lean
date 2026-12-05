import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141467_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141467_aux

theorem PEqualNP.Outside.L_meta_141467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635894321100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141467_aux.witness, PEqualNP.Outside.L_meta_141467_aux.basis, by decide, ?_⟩
  decide +kernel
