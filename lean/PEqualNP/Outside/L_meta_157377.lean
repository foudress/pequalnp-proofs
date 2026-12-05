import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157377_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157377_aux

theorem PEqualNP.Outside.L_meta_157377 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339123139405148415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157377_aux.witness, PEqualNP.Outside.L_meta_157377_aux.basis, by decide, ?_⟩
  decide +kernel
