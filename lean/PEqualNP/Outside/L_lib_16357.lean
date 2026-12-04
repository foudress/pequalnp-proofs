import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16357_aux

theorem PEqualNP.Outside.L_lib_16357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063272576433762303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16357_aux.witness, PEqualNP.Outside.L_lib_16357_aux.basis, by decide, ?_⟩
  decide +kernel
