import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144631_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144631_aux

theorem PEqualNP.Outside.L_meta_144631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5561982652175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144631_aux.witness, PEqualNP.Outside.L_meta_144631_aux.basis, by decide, ?_⟩
  decide +kernel
