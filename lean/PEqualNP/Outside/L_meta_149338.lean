import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149338_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149338_aux

theorem PEqualNP.Outside.L_meta_149338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782941110614971 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149338_aux.witness, PEqualNP.Outside.L_meta_149338_aux.basis, by decide, ?_⟩
  decide +kernel
