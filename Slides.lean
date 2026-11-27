import LeanTeX

/-! Slides for the Lean tutorial in `Tutorial/`. Build: `:LeanTexBuild` or
`lake exec GenerateSlides`; output in `build/slides.pdf`. -/

#usepackage amsmath
#usepackage amssymb
#usepackage booktabs
#usepackage listings

#latex_preamble [|
\usetheme{default}
\definecolor{leankw}{RGB}{0,51,179}
\definecolor{leantac}{RGB}{140,0,140}
\definecolor{leancom}{RGB}{110,120,110}
\definecolor{leanstr}{RGB}{6,125,23}
\lstdefinelanguage{lean}{
  morekeywords=[1]{theorem,lemma,example,def,noncomputable,fun,by,have,show,calc,
    variable,namespace,end,open,import,where,structure,instance,forall,exists,Prop,Type},
  morekeywords=[2]{intro,apply,exact,rfl,ring,ring_nf,linarith,nlinarith,positivity,
    norm_num,simp,simpa,constructor,left,right,rcases,obtain,use,rw,unfold,refine,funext},
  morekeywords=[3]{Real,Nat,Fin,Finset,Tendsto,nhds,nhdsWithin,atTop,atBot},
  keywordstyle=[1]\color{leankw}\bfseries,
  keywordstyle=[2]\color{leantac},
  keywordstyle=[3]\color{leankw},
  morecomment=[l]{--},
  morestring=[b]",
  sensitive=true,
  alsoletter={_}
}
\newcommand{\src}[1]{\par\vfill{\scriptsize\color{gray}#1\par}}
\lstset{language=lean, basicstyle=\ttfamily\footnotesize, columns=fullflexible, keepspaces=true,
  commentstyle=\color{leancom}\itshape, stringstyle=\color{leanstr},
  showstringspaces=false, upquote=true}
\setbeamertemplate{navigation symbols}{}
\setbeamerfont{frametitle}{series=\bfseries}
\title{Proving MPPI in Lean 4}
\subtitle{A five-lesson tutorial, from \texttt{rfl} to low-temperature limits}
\date{27 November 2026}
|]

#latex_slide do
  latex![| \titlepage |]

#latex_slide "Why prove MPPI facts?" do
  latex![|
\begin{itemize}
\item MPPI weights rollout $i$ with cost $S_i$ at temperature $\lambda$:
\[ w_i = \frac{e^{-S_i/\lambda}}{Z}, \qquad Z = \sum_{j} e^{-S_j/\lambda}. \]
\item Facts every MPPI paper uses, usually without proof:
  \begin{itemize}
  \item $w_i > 0$, $\sum_i w_i = 1$, $w_i \le 1$
  \item shifting all costs by $c$ leaves $w$ unchanged (the usual $S - \min S$ trick)
  \item $\lambda \to 0^+$: all weight goes to the cheapest rollout
  \end{itemize}
\item A simulation checks a few $S$, $\lambda$, $K$. A proof covers all of them.
\item Lean checks each proof: if it type-checks, it is correct.
\end{itemize}
|]

#latex_slide "The tutorial" do
  latex![|
\centering
\begin{tabular}{lll}
\toprule
Lesson & Topic & You prove \\
\midrule
L1 Basics & \texttt{\#eval}, \texttt{def}, \texttt{rfl} & a stage cost $x^2+u^2$ \\
L2 Tactics & goal shapes, \texttt{intro}, \texttt{linarith} & logic, algebra \\
L3 Mathlib & \texttt{exact?}, Loogle, finite sums & $e^{x+y} = e^x e^y$ \\
L4 Weights & \texttt{div\_pos}, \texttt{sum\_div} & $w_i > 0$, $\sum w_i = 1$, shift \\
L5 Limits & filters, \texttt{Tendsto}, squeeze & $w_{i^*} \to 1$ \\
\bottomrule
\end{tabular}
\vspace{1em}

\raggedright
L1--L3 teach the tools, L4--L5 use them on MPPI.
Every \texttt{sorry} is an exercise: a hole Lean accepts but warns about.
Solutions: \texttt{Tutorial/Solutions.lean}.
|]

#latex_slide "Where things are proven" do
  latex![|
\footnotesize
\begin{tabular}{lll}
\toprule
Statement & Lean name & File \\
\midrule
$Z > 0$ & \texttt{partition\_pos} & \texttt{MppiLean/Weights.lean} \\
$w_i > 0$ & \texttt{weights\_pos} & \texttt{MppiLean/Weights.lean} \\
$\sum_i w_i = 1$ & \texttt{sum\_weights} & \texttt{MppiLean/Weights.lean} \\
$w(S - c) = w(S)$ & \texttt{weights\_sub\_const} & \texttt{MppiLean/Weights.lean} \\
$e^{-d/\lambda} \to 0$ & \texttt{tendsto\_exp\_neg\_div\_nhdsGT} & \texttt{MppiLean/Temperature.lean} \\
$w_j \le e^{-(S_j - S_i)/\lambda}$ & \texttt{weights\_le\_exp\_sub} & \texttt{MppiLean/Temperature.lean} \\
$S_i < S_j \Rightarrow w_j \to 0$ & \texttt{tendsto\_weights\_zero} & \texttt{MppiLean/Temperature.lean} \\
$i$ unique min $\Rightarrow w_i \to 1$ & \texttt{tendsto\_weights\_one} & \texttt{MppiLean/Temperature.lean} \\
\midrule
$w_i \le 1$, $S_i < S_j \Rightarrow w_j < w_i$ & exercises 4.3, 4.4 & \texttt{Tutorial/L4Weights.lean} \\
\bottomrule
\end{tabular}
\vspace{0.8em}

\raggedright
\texttt{MppiLean/} is the library: every proof there is complete (no \texttt{sorry}).
\texttt{Tutorial/L1..L5} are the lessons: you re-prove the same facts as exercises.
The table reads top to bottom as a proof: positivity, sum to one, shift, then the limit.
All exercise solutions: \texttt{Tutorial/Solutions.lean}, one section per lesson.
|]

#latex_slide [fragile] "L1: propositions are types" do
  latex![|
In Lean a statement is a type, and a proof of it is a value of that type.
\begin{lstlisting}
def double (n : Nat) : Nat := 2 * n

#check (2 + 2 = 4)       -- 2 + 2 = 4 : Prop     (a statement is a Prop)
example : 2 + 2 = 4 := rfl
theorem double_three : double 3 = 6 := rfl
\end{lstlisting}
\begin{itemize}
\item \texttt{rfl} proves \texttt{a = a}. Lean unfolds \texttt{double 3} to \texttt{2 * 3}
      and computes \texttt{6}, so both sides agree.
\item The checker only asks: does this value have the type I claimed?
      That is why a type-checked proof is trusted.
\item \texttt{theorem} names the statement; \texttt{example} does not.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L1Basics.lean}, sections 2--3. Exercises 1.1, 1.2.
Solutions: \texttt{Tutorial/Solutions.lean}, Lesson 1.}
|]

#latex_slide [fragile] "L1: a tactic proof" do
  latex![|
Most proofs are \texttt{by} plus tactics. Each tactic rewrites the goal until none is left.
\begin{lstlisting}
noncomputable def cost (x u : Real) : Real := x ^ 2 + u ^ 2

example (x : Real) : cost x 0 = x ^ 2 := by
  unfold cost     -- goal: x ^ 2 + 0 ^ 2 = x ^ 2
  ring            -- commutative-ring identity
\end{lstlisting}
\begin{itemize}
\item \texttt{unfold cost} replaces the name by its body: the goal is plain algebra.
\item \texttt{ring} closes any identity that holds in every commutative ring.
\item \texttt{noncomputable}: reals cannot be run by \texttt{\#eval}, but can be proven about.
\item The infoview shows hypotheses above the line, the goal after \texttt{|-}.
      Done when it says ``No goals''.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L1Basics.lean}, exercise 1.3. Solutions: \texttt{Tutorial/Solutions.lean}, Lesson 1.}
|]

#latex_slide [fragile] "L2: what the infoview shows" do
  latex![|
Put the cursor on a line inside a proof:
\begin{verbatim}
hp : P        <- ABOVE the line: what you HAVE (hypotheses)
hq : Q
|- P /\ Q     <- AFTER |- : what you MUST PROVE (the goal)
\end{verbatim}
\begin{itemize}
\item \texttt{hp : P} is a box labelled \texttt{hp} holding a proof of $P$.
      The name is free.
\item \texttt{h : P -> Q} is a machine: feed it a proof of $P$, get a proof of $Q$.
      So \texttt{h hp : Q}.
\item A tactic rewrites the goal into an easier one, sometimes adds a hypothesis.
      Think of it as a backward step: ``to prove this, it is enough to prove that''.
\item Done when the infoview says ``No goals''.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L2Tactics.lean}. Solutions: \texttt{Tutorial/Solutions.lean}, Lesson 2.}
|]

#latex_slide "L2: pick the tactic by the shape of the goal" do
  latex![|
\centering\small
\begin{tabular}{lll}
\toprule
Goal & To prove it & To use hypothesis \texttt{h} \\
\midrule
$P \to Q$ & \texttt{intro hp} & \texttt{apply h}, \texttt{h hp} \\
$\forall x,\ P\,x$ & \texttt{intro x} & \texttt{h a} \\
$P \wedge Q$ & \texttt{constructor} & \texttt{h.1}, \texttt{h.2} \\
$P \vee Q$ & \texttt{left} / \texttt{right} & \texttt{rcases} \\
$\exists x,\ P\,x$ & \texttt{use a} & \texttt{obtain} \\
$a = b$ & \texttt{rfl}, \texttt{ring} & \texttt{rw [h]} \\
\bottomrule
\end{tabular}
\vspace{0.8em}

\raggedright\small
Why this works: the goal's outermost symbol says how a proof is built.
\begin{itemize}
\item $P \to Q$: assume $P$ and show $Q$ (like a lemma with a premise), so \texttt{intro}.
\item $P \wedge Q$: you owe both parts, so \texttt{constructor} makes two goals.
\item $\exists x$: you must name a witness, so \texttt{use a}.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L2Tactics.lean}. Exercises 2.1 to 2.3.}
|]

#latex_slide "L2: closing tactics" do
  latex![|
\centering\small
\begin{tabular}{ll}
\toprule
Tactic & Closes the goal when \\
\midrule
\texttt{exact e} & the term \texttt{e} has exactly the goal's type \\
\texttt{rfl} & both sides are the same \\
\texttt{ring} & it is a ring identity, e.g. $(a+b)^2 = a^2 + 2ab + b^2$ \\
\texttt{linarith} & a linear (in)equality follows from the hypotheses \\
\texttt{nlinarith} & as \texttt{linarith}, also multiplying hypotheses \\
\texttt{positivity} & it is $0 < e$ or $0 \le e$, by the shape of $e$ \\
\texttt{norm\_num} & it is a numeric fact \\
\texttt{simp} & Mathlib's simp lemmas reduce it to \texttt{True} \\
\bottomrule
\end{tabular}
\vspace{0.8em}

\raggedright
\begin{itemize}
\item These end a branch: the goal is closed, no steps follow. \texttt{ring}, \texttt{linarith}, \texttt{norm\_num} and \texttt{positivity} search for the proof themselves.
\item \texttt{linarith} is the one you will use most: it combines hypotheses linearly,
      like a linear-programming certificate.
\item Classic mistake: \texttt{constructor} on a goal \texttt{P -> Q}.
      Wrong shape: use \texttt{intro}.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L2Tactics.lean}. Exercises 2.4 to 2.6.}
|]

#latex_slide [fragile] "L2 worked: intro, apply, exact" do
  latex![|
Goal \texttt{P -> Q}: ``assume $P$, then show $Q$''.
\begin{lstlisting}
example (P Q : Prop) (hpq : P -> Q) : P -> Q := by
  -- HAVE: hpq : P -> Q          MUST PROVE: P -> Q
  intro hp
  -- HAVE: hpq : P -> Q, hp : P  MUST PROVE: Q
  apply hpq
  -- HAVE: hpq : P -> Q, hp : P  MUST PROVE: P
  exact hp
  -- No goals.
\end{lstlisting}
\begin{itemize}
\item \texttt{intro} because the goal has shape \texttt{->}: the premise moves above the line.
\item \texttt{apply hpq}: ``to get $Q$ it is enough to get $P$''. The goal becomes $P$.
\item \texttt{exact hp}: the hypothesis has exactly the goal's type.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L2Tactics.lean}. Exercise 2.1 chains two implications.}
|]

#latex_slide [fragile] "L2 worked: and" do
  latex![|
\begin{lstlisting}
example (P Q : Prop) (hp : P) (hq : Q) : P /\ Q := by
  constructor            -- two goals: P, then Q
  . exact hp             -- `.` focuses on the first goal: MUST PROVE P
  . exact hq             -- second goal: MUST PROVE Q

example (P Q : Prop) : P /\ Q -> Q /\ P := by
  intro h                -- h : P /\ Q      MUST PROVE: Q /\ P
  exact And.intro h.2 h.1
                         -- h.2 : Q and h.1 : P, so And.intro builds Q /\ P
\end{lstlisting}
\begin{itemize}
\item \texttt{h.1} and \texttt{h.2} are the two halves of the pair \texttt{h}.
\item \texttt{And.intro a b} builds a proof of $A \wedge B$ from proofs of $A$ and $B$.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L2Tactics.lean}. Exercise 2.2 uses \texttt{rcases} on an or.}
|]

#latex_slide [fragile] "L2 worked: exists, for all, rewriting" do
  latex![|
\begin{lstlisting}
example : exists n : Nat, n + 2 = 5 := by
  use 3                  -- MUST PROVE: 3 + 2 = 5, Lean checks it itself

example : forall x : Real, 0 <= x ^ 2 := by
  intro x                -- HAVE: x : Real     MUST PROVE: 0 <= x ^ 2
  positivity             -- a square is nonnegative, read off the shape x ^ 2

example (a b c : Real) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1, h2]            -- a = c  becomes  b = c  becomes  c = c, closed by rfl
\end{lstlisting}
\begin{itemize}
\item \texttt{use} supplies the witness; the rest is a plain fact about it.
\item \texttt{rw [h]} replaces the left side of \texttt{h} by its right side in the goal.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L2Tactics.lean}. Exercise 2.3 uses \texttt{use}.}
|]

#latex_slide [fragile] "L2 worked: calc and linarith" do
  latex![|
\begin{lstlisting}
example (a b : Real) (h : a = 2 * b) (hb : b = 3) : a + 1 = 7 := by
  calc a + 1 = 2 * b + 1 := by rw [h]     -- a becomes 2 * b
    _ = 2 * 3 + 1 := by rw [hb]           -- b becomes 3
    _ = 7 := by norm_num                  -- pure arithmetic

example (x y : Real) (hx : 0 < x) (hxy : x < y) : 0 < y := by
  linarith               -- from 0 < x and x < y, add them: 0 < y
\end{lstlisting}
\begin{itemize}
\item \texttt{calc} is a hand-written chain: each line is one step with its own proof,
      and \texttt{\_} stands for the previous right side.
\item Use \texttt{calc} when you want to see the steps; \texttt{linarith} when they are linear.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L2Tactics.lean}. Exercises 2.4 to 2.6.}
|]

#latex_slide "L2 exercises" do
  latex![|
\small
\begin{tabular}{lll}
\toprule
& Prove & Hint \\
\midrule
2.1 & $(P \to Q) \to (Q \to R) \to (P \to R)$ & \texttt{intro hp}, two \texttt{apply} \\
2.2 & $P \vee Q \to Q \vee P$ & \texttt{intro h}, \texttt{rcases}, \texttt{left}/\texttt{right} \\
2.3 & $\exists x \in \mathbb{R},\ x^2 = 4$ & \texttt{use}, then \texttt{norm\_num} \\
2.4 & $x + y = 3,\ x - y = 1 \Rightarrow x = 2$ & one tactic \\
2.5 & $(a+b)^2 = a^2 + 2ab + b^2$ & one tactic \\
2.6 & $a, b > 0 \Rightarrow 0 < ab + a$ & \texttt{have} from \texttt{mul\_pos}, \texttt{linarith} \\
\bottomrule
\end{tabular}
\vspace{0.8em}

\raggedright
Method: read the goal's shape, pick the tactic from the table, look at the new goal, repeat.
If stuck, write the infoview state in a comment after each line, as in the worked examples.

\src{Exercises are the \texttt{sorry}s in \texttt{Tutorial/L2Tactics.lean}. Solutions: \texttt{Tutorial/Solutions.lean}, Lesson 2.}
|]

#latex_slide [fragile] "L3: searching Mathlib" do
  latex![|
Mathlib has about 250k theorems: you search, you do not memorize.
\begin{itemize}
\item Names spell the statement, conclusion first:
      \texttt{mul\_pos : 0 < a -> 0 < b -> 0 < a * b}.
      To find ``exp is monotone'', guess \texttt{Real.exp\_lt\_exp}, then \texttt{\#check} it.
\item \texttt{exact?}, \texttt{apply?}, \texttt{rw?} search for the lemma. Paste the answer
      in and delete the search: they are slow.
\item Loogle searches by pattern (\texttt{Real.exp (\_ + \_)}), LeanSearch by plain English.
\end{itemize}
\begin{lstlisting}
#check Real.exp_pos        -- forall x, 0 < Real.exp x
#check @Finset.sum_div     -- `@` also shows the implicit arguments
\end{lstlisting}
\src{Lesson: \texttt{Tutorial/L3Mathlib.lean}, sections 1--3. Exercises 3.1, 3.2.
Solutions: \texttt{Tutorial/Solutions.lean}, Lesson 3.}
|]

#latex_slide [fragile] "L3: iff lemmas and finite sums" do
  latex![|
\texttt{Real.exp\_lt\_exp} is an iff: $e^x < e^y \iff x < y$.
\texttt{.mpr} reads it right to left: from $x < y$ get $e^x < e^y$.
\begin{lstlisting}
example (x : Real) (h : x < 0) : Real.exp x < 1 := by
  rw [<- Real.exp_zero]     -- write 1 as exp 0
  exact Real.exp_lt_exp.mpr h

example (f g : Fin 3 -> Real) :
    (Finset.univ.sum fun i => f i + g i) = Finset.univ.sum f + Finset.univ.sum g :=
  Finset.sum_add_distrib
\end{lstlisting}
\begin{itemize}
\item Goal $e^x < 1$ becomes $e^x < e^0$; \texttt{h : x < 0} is exactly the right side.
\item $K$ rollouts: index type \texttt{Fin K} (the numbers $0..K-1$),
      \texttt{Finset.univ.sum f} is $\sum_i f(i)$. Same sum you write in the weights.
\end{itemize}
\src{Lesson: \texttt{Tutorial/L3Mathlib.lean}, sections 4--5. Exercises 3.3, 3.4.
Solutions: \texttt{Tutorial/Solutions.lean}, Lesson 3.}
|]

#latex_slide [fragile] "L4: the MPPI weights" do
  latex![|
The library definition, a softmax of $-S/\lambda$:
\begin{lstlisting}
noncomputable def weights (lam : Real) (S : Idx -> Real)
    (i : Idx) : Real :=
  Real.exp (-S i / lam) / univ.sum fun j => Real.exp (-S j / lam)
\end{lstlisting}
\begin{itemize}
\item Read it as $w_i = e_i / Z$ with $e_i = e^{-S_i/\lambda}$ and $Z = \sum_j e_j$.
\item \texttt{Idx} is any finite type of rollout indices, e.g. \texttt{Fin K}.
\item \texttt{univ.sum f} is $\sum_{j} f_j$ over all indices.
\item \texttt{lam} because \texttt{\textbackslash lambda} is a Lean keyword.
\item In Lean, $x / 0 = 0$: so every positivity fact needs $Z > 0$,
      which needs at least one rollout (\texttt{[Nonempty Idx]}).
\end{itemize}
\src{Library: \texttt{MppiLean/Weights.lean}. Lesson: \texttt{Tutorial/L4Weights.lean}
(there the same function is called \texttt{w}).}
|]

#latex_slide [fragile] "L4 proof: the weights are positive" do
  latex![|
Math: $e_i > 0$, so $Z = \sum_j e_j > 0$ (a sum of positive terms), so $w_i = e_i/Z > 0$.
\begin{lstlisting}
lemma partition_pos [Nonempty Idx] (lam : Real) (S : Idx -> Real) :
    0 < univ.sum fun j => Real.exp (-S j / lam) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem weights_pos (lam : Real) (S : Idx -> Real) (i : Idx) :
    0 < weights lam S i :=
  -- (library first builds `Nonempty Idx` from i; line omitted, Unicode brackets)
  div_pos (Real.exp_pos _) (partition_pos lam S)
\end{lstlisting}
\begin{itemize}
\item Term-mode proof: no \texttt{by}, the proof is one expression whose type is the goal.
\item \texttt{Real.exp\_pos x : 0 < Real.exp x}. The \texttt{\_} is filled in by unification.
\item \texttt{sum\_pos} needs: every term positive (the \texttt{fun}), and the index set nonempty.
\item \texttt{div\_pos : 0 < a -> 0 < b -> 0 < a / b} is exactly the shape of the goal.
\end{itemize}
\src{\texttt{MppiLean/Weights.lean}: \texttt{partition\_pos}, \texttt{weights\_pos}. Exercise 4.1.}
|]

#latex_slide [fragile] "L4 proof: the weights sum to one" do
  latex![|
Math: $\sum_i \frac{e_i}{Z} = \frac{1}{Z}\sum_i e_i = \frac{Z}{Z} = 1$. The goal after each line:
\begin{lstlisting}
theorem sum_weights [Nonempty Idx] (lam : Real) (S : Idx -> Real) :
    (univ.sum fun i => weights lam S i) = 1 := by
  -- goal: sum_i weights lam S i = 1
  simp only [weights]
  -- goal: sum_i (e_i / Z) = 1       (weights replaced by its body)
  rw [<- sum_div, div_self (partition_pos lam S).ne']
  -- after <- sum_div:  (sum_i e_i) / Z = 1
  -- after div_self:    1 = 1, closed by rfl automatically
\end{lstlisting}
\begin{itemize}
\item \texttt{simp only [weights]}: unfold the definition, nothing else.
\item \texttt{sum\_div}: $(\sum_i f_i)/a = \sum_i (f_i/a)$. With \texttt{<-} Lean rewrites
      right-to-left: it finds $\sum_i (e_i/Z)$ and pulls $Z$ out.
\item \texttt{div\_self} needs $Z \ne 0$: \texttt{.ne'} turns $0 < Z$ into $Z \ne 0$.
\end{itemize}
\src{\texttt{MppiLean/Weights.lean}: \texttt{sum\_weights}. Exercise 4.2.}
|]

#latex_slide [fragile] "L4 proof: shifting the costs" do
  latex![|
Math: $e^{-(S_j - c)/\lambda} = e^{-S_j/\lambda}\,e^{c/\lambda}$; the common factor $e^{c/\lambda}$ cancels in $e_i / \sum_j e_j$.
\begin{lstlisting}
theorem weights_sub_const (lam c : Real) (S : Idx -> Real) :
    weights lam (fun i => S i - c) = weights lam S := by
  funext i                         -- equal functions: equal at every i
  have h : forall j, Real.exp (-(S j - c) / lam)
      = Real.exp (-S j / lam) * Real.exp (c / lam) := by
    intro j
    rw [<- Real.exp_add]           -- e^a e^b = e^(a+b)
    ring_nf                        -- exponents agree
  simp only [weights, h, <- sum_mul]  -- pull e^(c/lam) out of the sum
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'  -- (a k)/(b k) = a/b
\end{lstlisting}
Why it matters: implementations subtract $\min_j S_j$ before \texttt{exp} to avoid overflow.
This theorem says that changes nothing.
\src{\texttt{MppiLean/Weights.lean}: \texttt{weights\_sub\_const}. Exercise 4.5.}
|]

#latex_slide "L4 proof: shifting, what each step does" do
  latex![|
\begin{itemize}
\item \texttt{funext i}: the goal compares two functions of $i$. Two functions are equal
      if they agree at every $i$, so fix an arbitrary $i$ and prove the equation for it.
\item \texttt{have h : forall j, ...}: a helper fact. It is stated for all $j$, so
      \texttt{simp} can reuse it for each term of the sum.
\item \texttt{rw [<- Real.exp\_add]}: the lemma says $e^{a+b} = e^a e^b$. With \texttt{<-}
      Lean finds the right side $e^a e^b$ in the goal and replaces it by $e^{a+b}$.
\item \texttt{ring\_nf}: both exponents, $-(S_j - c)/\lambda$ and
      $-S_j/\lambda + c/\lambda$, normalize to the same expression.
\item \texttt{simp only [weights, h, <- sum\_mul]}: unfold \texttt{weights}, rewrite every
      shifted exponential with \texttt{h}, then pull the constant factor out of $Z$:
      $\sum_j (e_j k) = (\sum_j e_j)\,k$.
\item The goal is now $\dfrac{e_i\,k}{Z\,k} = \dfrac{e_i}{Z}$ with $k = e^{c/\lambda}$.
      \texttt{mul\_div\_mul\_right} cancels $k$; it needs $k \ne 0$, which is
      \texttt{(Real.exp\_pos \_).ne'}.
\end{itemize}
\src{\texttt{MppiLean/Weights.lean}: \texttt{weights\_sub\_const}. Exercise 4.5.}
|]

#latex_slide "L5: the low-temperature limit, math first" do
  latex![|
Let $i$ be the cheapest rollout, $j \ne i$, gap $d = S_j - S_i > 0$.
Three ideas:
\begin{enumerate}
\item $Z$ is a sum of positive terms, so it is at least any one term: $Z \ge e^{-S_i/\lambda}$.
\item A bigger denominator gives a smaller fraction:
\[ 0 < w_j \le \frac{e^{-S_j/\lambda}}{e^{-S_i/\lambda}} = e^{-d/\lambda}. \]
\item As $\lambda \to 0^+$, $-d/\lambda \to -\infty$, so $e^{-d/\lambda} \to 0$.
  The squeeze theorem gives $w_j \to 0$.
\end{enumerate}
Weights sum to one, so $w_i = 1 - \sum_{j \ne i} w_j \to 1 - 0 = 1$.

Why the bound: we cannot compute $Z$ in closed form, but we only need an upper
bound on $w_j$ that already goes to $0$.
\src{Lean version: \texttt{MppiLean/Temperature.lean}, next slides. Lesson: \texttt{Tutorial/L5Limits.lean}.}
|]

#latex_slide "L5: limits in Mathlib are filters" do
  latex![|
A \alert{filter} says what ``close to something'' means: a family of
neighbourhoods.
\begin{itemize}
\item \texttt{Tendsto f F G}: every $G$-neighbourhood of the output pulls back
  to an $F$-neighbourhood of the input.
\item That is the $\varepsilon$--$\delta$ definition: $G$ gives the $\varepsilon$,
  $F$ gives the $\delta$. Changing $F$ or $G$ gives every kind of limit.
\end{itemize}
\vspace{0.3em}

\centering\small
\begin{tabular}{ll}
\toprule
Filter & Textbook \\
\midrule
\texttt{nhds a} & $x \to a$ \\
\texttt{nhdsWithin a (Set.Ioi a)} & $x \to a^+$: near $a$ and $x > a$ \\
\texttt{atTop} / \texttt{atBot} & $x \to \pm\infty$ \\
\bottomrule
\end{tabular}
\vspace{0.3em}

\raggedright
For MPPI, $\lambda \to 0^+$ is \texttt{nhdsWithin 0 (Set.Ioi 0)}:
$\lambda$ is a temperature, so it stays positive.
\src{Full toolbox table: top of \texttt{Tutorial/L5Limits.lean}.}
|]

#latex_slide [fragile] "L5: build limits from pieces" do
  latex![|
Never unfold \texttt{Tendsto}. Chain known limits instead.
\begin{lstlisting}
-- exp (-x) -> 0 as x -> +infinity
example : Tendsto (fun x : Real => Real.exp (-x)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

-- 1 / x -> +infinity as x -> 0+
example : Tendsto (fun x : Real => 1 / x) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  simpa using tendsto_inv_nhdsGT_zero         -- Mathlib states it with x^(-1)
\end{lstlisting}
\begin{itemize}
\item \texttt{g.comp f} is ``$g$ after $f$'': $f$ must land where $g$ has a limit.
\item First example: inner $-x \to -\infty$, outer $e^y \to 0$ as $y \to -\infty$.
\item Other pieces: \texttt{.add}, \texttt{.const\_mul}, \texttt{.congr},
  squeeze \texttt{tendsto\_of\_tendsto\_of\_tendsto\_of\_le\_of\_le}.
\end{itemize}
\src{\texttt{Tutorial/L5Limits.lean}: worked examples.}
|]

#latex_slide [fragile] "L5 proof: exp(-d/lambda) tends to 0" do
  latex![|
Chain: $\lambda \to 0^+$, so $1/\lambda \to +\infty$, so $-d/\lambda \to -\infty$,
so $e^{-d/\lambda} \to 0$.
\begin{lstlisting}
lemma tendsto_exp_neg_div_nhdsGT {d : Real} (hd : 0 < d) :
    Tendsto (fun lam => Real.exp (-d / lam)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have h : Tendsto (fun lam : Real => -d * Inv.inv lam)
      (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos hd)
  refine (Real.tendsto_exp_atBot.comp h).congr fun lam => ?_
  simp [div_eq_mul_inv]
\end{lstlisting}
\begin{itemize}
\item \texttt{h}: $1/\lambda \to +\infty$, times $-d<0$, gives $-\infty$.
\item \texttt{.comp h}: exp after \texttt{h}. It has the form $e^{-d \cdot \lambda^{-1}}$.
\item \texttt{.congr}: the goal says $-d/\lambda$; \texttt{simp} shows
  $-d/\lambda = -d\lambda^{-1}$.
\end{itemize}
\src{\texttt{MppiLean/Temperature.lean}: \texttt{tendsto\_exp\_neg\_div\_nhdsGT}. Exercises 5.2, 5.3.
(Lines wrapped for the slide.)}
|]

#latex_slide [fragile] "L5 proof: the bound on a worse rollout" do
  latex![|
Math: $Z$ contains the term $e^{-S_i/\lambda}$, so $Z \ge e^{-S_i/\lambda}$, and a bigger
denominator gives a smaller fraction.
\begin{lstlisting}
lemma weights_le_exp_sub (lam : Real) (S : Idx -> Real) (i j : Idx) :
    weights lam S j <= Real.exp (-(S j - S i) / lam) := by
  have hZ : Real.exp (-S i / lam) <= univ.sum fun k => Real.exp (-S k / lam) :=
    single_le_sum (f := fun k => Real.exp (-S k / lam))
      (fun k _ => (Real.exp_pos _).le) (mem_univ i)   -- one term <= the sum
  calc weights lam S j
      <= Real.exp (-S j / lam) / Real.exp (-S i / lam) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ
    _ = Real.exp (-(S j - S i) / lam) := by
        rw [<- Real.exp_sub]                         -- e^a / e^b = e^(a-b)
        ring_nf
\end{lstlisting}
\begin{itemize}
\item \texttt{single\_le\_sum} needs every term $\ge 0$: that is \texttt{(Real.exp\_pos \_).le}.
\item \texttt{div\_le\_div\_of\_nonneg\_left} needs both denominators positive, plus \texttt{hZ}.
\item Holds for every $\lambda$: no limit yet.
\end{itemize}
\src{\texttt{MppiLean/Temperature.lean}: \texttt{weights\_le\_exp\_sub}. Exercise 5.4.}
|]

#latex_slide [fragile] "L5 proof: worse rollouts lose all weight" do
  latex![|
Math: $0 < w_j \le e^{-d/\lambda}$ with $d = S_j - S_i > 0$, and $e^{-d/\lambda} \to 0$:
squeeze. The bounds hold for every $\lambda$, so they are plain functions of \texttt{lam}.
\begin{lstlisting}
theorem tendsto_weights_zero (S : Idx -> Real) {i j : Idx} (h : S i < S j) :
    Tendsto (fun lam => weights lam S j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds                              -- lower: 0 -> 0
    (tendsto_exp_neg_div_nhdsGT (sub_pos.mpr h))    -- upper: e^(-d/lam) -> 0
    (fun lam => (weights_pos lam S j).le)           -- 0 <= w_j
    (fun lam => weights_le_exp_sub lam S i j)       -- w_j <= e^(-d/lam)
\end{lstlisting}
\begin{itemize}
\item The squeeze lemma takes 4 arguments: the two limits, then the two bounds.
\item \texttt{sub\_pos.mpr h} turns $S_i < S_j$ into $0 < S_j - S_i$, the $d > 0$ the limit needs.
\item \texttt{tendsto\_exp\_neg\_div\_nhdsGT}: $1/\lambda \to +\infty$, so $-d/\lambda \to -\infty$,
      and $e^x \to 0$ as $x \to -\infty$. Chained with \texttt{.comp}.
\end{itemize}
\src{\texttt{MppiLean/Temperature.lean}: \texttt{tendsto\_weights\_zero},
\texttt{tendsto\_exp\_neg\_div\_nhdsGT}. Exercises 5.2, 5.3, 5.5.}
|]

#latex_slide [fragile] "L5 proof: the best rollout, step 1 (algebra)" do
  latex![|
Math: weights sum to one, so $w_i = 1 - \sum_{j \ne i} w_j$. No limit yet, just algebra.
\begin{lstlisting}[basicstyle=\ttfamily\scriptsize]
theorem tendsto_weights_one (S : Idx -> Real) {i : Idx}
    (h : forall j, Ne j i -> S i < S j) :
    Tendsto (fun lam => weights lam S i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  classical
  -- (one more setup line, `have : Nonempty Idx := ...` from i, is omitted here)
  have hsum : forall lam, weights lam S i
      = 1 - (univ.erase i).sum fun j => weights lam S j := by   -- w_i = 1 - rest
    intro lam
    rw [<- sum_weights lam S,                  -- 1 becomes sum_j w_j
        <- add_sum_erase _ _ (mem_univ i),     -- sum_j = w_i + sum over erase
        add_sub_cancel_right]                  -- (w_i + r) - r = w_i
\end{lstlisting}
\begin{itemize}
\item \texttt{univ.erase i}: all rollouts except $i$. It is the index set of ``the rest''.
\item \texttt{add\_sum\_erase}: pull one term out of a sum, $\sum_{\text{univ}} f = f(i) + \sum_{\text{erase}} f$.
      \texttt{mem\_univ i} proves $i$ is in the set.
\item After the three rewrites both sides are $w_i$ and \texttt{rw} closes the goal by \texttt{rfl}.
\end{itemize}
\src{\texttt{MppiLean/Temperature.lean}: \texttt{tendsto\_weights\_one}, first half. Exercise 5.6.}
|]

#latex_slide [fragile] "L5 proof: the best rollout, step 2 (the limit)" do
  latex![|
Math: each $w_j \to 0$, so the finite sum of them $\to 0$, so $1 - \text{rest} \to 1 - 0 = 1$.
\begin{lstlisting}[basicstyle=\ttfamily\scriptsize]
  -- continuing inside tendsto_weights_one, after hsum
  have hrest : Tendsto (fun lam => (univ.erase i).sum fun j => weights lam S j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_finsetSum (univ.erase i)
      (fun j hj => tendsto_weights_zero S (h j (ne_of_mem_erase hj)))
  have h1 := (tendsto_const_nhds (x := (1 : Real))).sub hrest   -- 1 - rest -> 1 - 0
  rw [sub_zero] at h1                                           -- 1 - 0 becomes 1
  exact h1.congr fun lam => (hsum lam).symm                     -- same function as w_i
\end{lstlisting}
\begin{itemize}
\item \texttt{tendsto\_finsetSum}: a finite sum of functions with limits $a_j$ has limit $\sum a_j$.
      Here every $a_j = 0$; \texttt{simpa} simplifies $\sum 0$ to $0$.
      \texttt{ne\_of\_mem\_erase hj} gives $j \ne i$, which \texttt{h} needs.
\item \texttt{.sub}: limits respect subtraction, constant $1$ minus the rest.
\item \texttt{.congr}: if two functions agree everywhere, a limit of one is a limit of the other.
      \texttt{hsum} says $w_i = 1 - \text{rest}$; \texttt{.symm} flips it to the direction \texttt{.congr} wants.
\end{itemize}
\src{\texttt{MppiLean/Temperature.lean}: \texttt{tendsto\_weights\_one}, second half. Exercise 5.6.}
|]

#latex_slide [fragile] "The result" do
  latex![|
\begin{lstlisting}
theorem tendsto_weights_one (S : Idx -> Real) {i : Idx}
    (h : forall j, Ne j i -> S i < S j) :
    Tendsto (fun lam => weights lam S i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
\end{lstlisting}
\begin{itemize}
\item Hypothesis: rollout $i$ is the \emph{unique} cheapest, $S_i < S_j$ for all $j \ne i$.
\item Conclusion: $w_i \to 1$ as $\lambda \to 0^+$, and (previous theorem) every other $w_j \to 0$.
\item For MPPI (a consequence, not itself proven in Lean): the update
      $u^+ = \sum_j w_j u_j$ tends to $u_i$, the best sampled control: an argmin over the samples.
\item How small is small: $w_j \le e^{-(S_j - S_i)/\lambda}$ for every $\lambda$,
      so $\lambda$ must be well below the cost gaps.
\item Open question: with several rollouts tied for the minimum the hypothesis fails;
      this file does not treat that case.
\end{itemize}
\src{\texttt{MppiLean/Temperature.lean}: \texttt{tendsto\_weights\_one},
\texttt{weights\_le\_exp\_sub}. Exercise 5.6 (\texttt{Tutorial/L5Limits.lean}).}
|]
