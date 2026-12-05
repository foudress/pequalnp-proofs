import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140012_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140012_aux

theorem PEqualNP.Outside.L_meta_140012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389323178447208447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140012_aux.witness, PEqualNP.Outside.L_meta_140012_aux.basis, by decide, ?_⟩
  decide +kernel
