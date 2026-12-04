import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16878_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16878_aux

theorem PEqualNP.Outside.L_lib_16878 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229715858929508317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16878_aux.witness, PEqualNP.Outside.L_lib_16878_aux.basis, by decide, ?_⟩
  decide +kernel
