import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144109_aux

theorem PEqualNP.Outside.L_meta_144109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17511106974636310287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144109_aux.witness, PEqualNP.Outside.L_meta_144109_aux.basis, by decide, ?_⟩
  decide +kernel
