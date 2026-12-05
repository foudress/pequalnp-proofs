import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142227_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 3]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142227_aux

theorem PEqualNP.Outside.L_meta_142227 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967954637193215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142227_aux.witness, PEqualNP.Outside.L_meta_142227_aux.basis, by decide, ?_⟩
  decide +kernel
