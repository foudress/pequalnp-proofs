import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139373_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [2, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139373_aux

theorem PEqualNP.Outside.L_meta_139373 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940354033255510256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139373_aux.witness, PEqualNP.Outside.L_meta_139373_aux.basis, by decide, ?_⟩
  decide +kernel
