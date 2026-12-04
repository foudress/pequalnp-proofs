import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16784_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16784_aux

theorem PEqualNP.Outside.L_lib_16784 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17360515237600341920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16784_aux.witness, PEqualNP.Outside.L_lib_16784_aux.basis, by decide, ?_⟩
  decide +kernel
