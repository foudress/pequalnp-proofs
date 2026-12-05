import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144256_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144256_aux

theorem PEqualNP.Outside.L_meta_144256 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170081344258048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144256_aux.witness, PEqualNP.Outside.L_meta_144256_aux.basis, by decide, ?_⟩
  decide +kernel
