import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144290_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144290_aux

theorem PEqualNP.Outside.L_meta_144290 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70364449275903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144290_aux.witness, PEqualNP.Outside.L_meta_144290_aux.basis, by decide, ?_⟩
  decide +kernel
