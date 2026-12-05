import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147878_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147878_aux

theorem PEqualNP.Outside.L_meta_147878 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2004353023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147878_aux.witness, PEqualNP.Outside.L_meta_147878_aux.basis, by decide, ?_⟩
  decide +kernel
