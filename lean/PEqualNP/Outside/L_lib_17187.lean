import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17187_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 10]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17187_aux

theorem PEqualNP.Outside.L_lib_17187 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5174618170414041088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17187_aux.witness, PEqualNP.Outside.L_lib_17187_aux.basis, by decide, ?_⟩
  decide +kernel
