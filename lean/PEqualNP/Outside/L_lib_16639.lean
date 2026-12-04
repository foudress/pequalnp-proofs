import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16639_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [15, 8]⟩,
    ⟨.or, [16, 10]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16639_aux

theorem PEqualNP.Outside.L_lib_16639 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207388637897964604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16639_aux.witness, PEqualNP.Outside.L_lib_16639_aux.basis, by decide, ?_⟩
  decide +kernel
