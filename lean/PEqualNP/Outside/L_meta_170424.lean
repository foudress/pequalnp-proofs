import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170424_aux

theorem PEqualNP.Outside.L_meta_170424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56294136411123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170424_aux.witness, PEqualNP.Outside.L_meta_170424_aux.basis, by decide, ?_⟩
  decide +kernel
