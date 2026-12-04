import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16672_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16672_aux

theorem PEqualNP.Outside.L_lib_16672 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076742296999357484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16672_aux.witness, PEqualNP.Outside.L_lib_16672_aux.basis, by decide, ?_⟩
  decide +kernel
