import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157518_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157518_aux

theorem PEqualNP.Outside.L_meta_157518 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675837808892904195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157518_aux.witness, PEqualNP.Outside.L_meta_157518_aux.basis, by decide, ?_⟩
  decide +kernel
