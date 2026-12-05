import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149291_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149291_aux

theorem PEqualNP.Outside.L_meta_149291 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102338359951359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149291_aux.witness, PEqualNP.Outside.L_meta_149291_aux.basis, by decide, ?_⟩
  decide +kernel
