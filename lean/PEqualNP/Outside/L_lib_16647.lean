import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16647_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [13, 2]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [15, 8]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16647_aux

theorem PEqualNP.Outside.L_lib_16647 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17646493200026628147 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16647_aux.witness, PEqualNP.Outside.L_lib_16647_aux.basis, by decide, ?_⟩
  decide +kernel
