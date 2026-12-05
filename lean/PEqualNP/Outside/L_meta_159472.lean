import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159472_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 2]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159472_aux

theorem PEqualNP.Outside.L_meta_159472 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739658483167472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159472_aux.witness, PEqualNP.Outside.L_meta_159472_aux.basis, by decide, ?_⟩
  decide +kernel
