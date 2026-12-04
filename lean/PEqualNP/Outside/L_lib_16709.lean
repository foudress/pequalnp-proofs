import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16709_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16709_aux

theorem PEqualNP.Outside.L_lib_16709 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14792035006659122687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16709_aux.witness, PEqualNP.Outside.L_lib_16709_aux.basis, by decide, ?_⟩
  decide +kernel
