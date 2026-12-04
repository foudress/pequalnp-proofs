import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16923_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16923_aux

theorem PEqualNP.Outside.L_lib_16923 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (36178880724254704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16923_aux.witness, PEqualNP.Outside.L_lib_16923_aux.basis, by decide, ?_⟩
  decide +kernel
