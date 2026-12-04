import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16763_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16763_aux

theorem PEqualNP.Outside.L_lib_16763 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (787144686650326944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16763_aux.witness, PEqualNP.Outside.L_lib_16763_aux.basis, by decide, ?_⟩
  decide +kernel
