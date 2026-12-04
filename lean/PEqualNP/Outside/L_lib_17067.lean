import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17067_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17067_aux

theorem PEqualNP.Outside.L_lib_17067 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398876103977517077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17067_aux.witness, PEqualNP.Outside.L_lib_17067_aux.basis, by decide, ?_⟩
  decide +kernel
