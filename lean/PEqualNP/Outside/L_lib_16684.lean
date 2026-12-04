import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16684_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16684_aux

theorem PEqualNP.Outside.L_lib_16684 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723324392331739907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16684_aux.witness, PEqualNP.Outside.L_lib_16684_aux.basis, by decide, ?_⟩
  decide +kernel
