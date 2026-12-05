import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151240_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151240_aux

theorem PEqualNP.Outside.L_meta_151240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657974065463295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151240_aux.witness, PEqualNP.Outside.L_meta_151240_aux.basis, by decide, ?_⟩
  decide +kernel
