import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16374_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16374_aux

theorem PEqualNP.Outside.L_lib_16374 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423095035987972947 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16374_aux.witness, PEqualNP.Outside.L_lib_16374_aux.basis, by decide, ?_⟩
  decide +kernel
