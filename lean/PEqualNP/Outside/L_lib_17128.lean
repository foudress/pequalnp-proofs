import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17128_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17128_aux

theorem PEqualNP.Outside.L_lib_17128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17941479777082618879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17128_aux.witness, PEqualNP.Outside.L_lib_17128_aux.basis, by decide, ?_⟩
  decide +kernel
