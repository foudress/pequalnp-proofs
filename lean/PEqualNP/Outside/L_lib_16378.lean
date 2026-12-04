import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16378_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16378_aux

theorem PEqualNP.Outside.L_lib_16378 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15354413733505958128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16378_aux.witness, PEqualNP.Outside.L_lib_16378_aux.basis, by decide, ?_⟩
  decide +kernel
