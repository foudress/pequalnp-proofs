import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149110_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149110_aux

theorem PEqualNP.Outside.L_meta_149110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689345506758098943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149110_aux.witness, PEqualNP.Outside.L_meta_149110_aux.basis, by decide, ?_⟩
  decide +kernel
