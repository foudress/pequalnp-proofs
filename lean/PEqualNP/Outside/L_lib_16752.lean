import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16752_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 11]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16752_aux

theorem PEqualNP.Outside.L_lib_16752 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217243653542563779 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16752_aux.witness, PEqualNP.Outside.L_lib_16752_aux.basis, by decide, ?_⟩
  decide +kernel
