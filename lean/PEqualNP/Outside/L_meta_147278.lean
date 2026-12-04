import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147278_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147278_aux

theorem PEqualNP.Outside.L_meta_147278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394382592147456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147278_aux.witness, PEqualNP.Outside.L_meta_147278_aux.basis, by decide, ?_⟩
  decide +kernel
