import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156888_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156888_aux

theorem PEqualNP.Outside.L_meta_156888 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974274490237669199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_156888_aux.witness, PEqualNP.Outside.L_meta_156888_aux.basis, by decide, ?_⟩
  decide +kernel
