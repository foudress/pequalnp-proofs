import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151950_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151950_aux

theorem PEqualNP.Outside.L_meta_151950 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987084373368014984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151950_aux.witness, PEqualNP.Outside.L_meta_151950_aux.basis, by decide, ?_⟩
  decide +kernel
