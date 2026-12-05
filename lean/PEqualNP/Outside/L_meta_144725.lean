import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144725_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144725_aux

theorem PEqualNP.Outside.L_meta_144725 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18079976582627785448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144725_aux.witness, PEqualNP.Outside.L_meta_144725_aux.basis, by decide, ?_⟩
  decide +kernel
