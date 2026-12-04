import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16403_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16403_aux

theorem PEqualNP.Outside.L_lib_16403 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974399499218956561 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16403_aux.witness, PEqualNP.Outside.L_lib_16403_aux.basis, by decide, ?_⟩
  decide +kernel
