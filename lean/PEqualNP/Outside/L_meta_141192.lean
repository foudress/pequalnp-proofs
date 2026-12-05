import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141192_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141192_aux

theorem PEqualNP.Outside.L_meta_141192 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086452430249984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141192_aux.witness, PEqualNP.Outside.L_meta_141192_aux.basis, by decide, ?_⟩
  decide +kernel
