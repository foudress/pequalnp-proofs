import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16857_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16857_aux

theorem PEqualNP.Outside.L_lib_16857 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13416428907116167109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16857_aux.witness, PEqualNP.Outside.L_lib_16857_aux.basis, by decide, ?_⟩
  decide +kernel
