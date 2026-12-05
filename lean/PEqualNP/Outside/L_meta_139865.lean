import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139865_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [5, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139865_aux

theorem PEqualNP.Outside.L_meta_139865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871759537017454592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139865_aux.witness, PEqualNP.Outside.L_meta_139865_aux.basis, by decide, ?_⟩
  decide +kernel
