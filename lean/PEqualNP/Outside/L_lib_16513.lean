import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16513_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16513_aux

theorem PEqualNP.Outside.L_lib_16513 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657903914336000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16513_aux.witness, PEqualNP.Outside.L_lib_16513_aux.basis, by decide, ?_⟩
  decide +kernel
