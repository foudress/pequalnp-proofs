import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17146_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.and, [15, 12]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17146_aux

theorem PEqualNP.Outside.L_lib_17146 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6185131134307122944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17146_aux.witness, PEqualNP.Outside.L_lib_17146_aux.basis, by decide, ?_⟩
  decide +kernel
