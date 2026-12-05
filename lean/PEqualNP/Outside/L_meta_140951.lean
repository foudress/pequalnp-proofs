import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140951_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140951_aux

theorem PEqualNP.Outside.L_meta_140951 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771806776902811648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140951_aux.witness, PEqualNP.Outside.L_meta_140951_aux.basis, by decide, ?_⟩
  decide +kernel
